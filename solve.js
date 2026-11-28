// diff-speed entry: a faster drop-in for makefun-diff 1.0.0.
// Own implementation, written from the published rule (not copied from the
// reference): line interning to integers, common prefix/suffix trim, Myers's
// greedy search over Int32Arrays with a full V trace so backtracking
// reproduces the reference's exact edit script (deletion wins ties), then
// the same patch rendering. No dependencies, no WASM, no caching between cases.

const KEEP = 0;
const DELETE = 1;
const INSERT = 2;
const CONTEXT = 3;
const FORMAT = 'makefun-diff/1';

// Myers's greedy search (V trace) + backtrack. Returns the middle's runs
// [{kind, count}] in order. Exact: deletion wins ties, no edge pruning.
function myersRuns(aMid, bMid, N, M) {
  // ---- Myers's greedy search, V trace ----
  // trace is one flat Int32Array: row d starts at d*d, slot k+d holds V_d[k],
  // the furthest old-lines count reached on diagonal k after d edits and its
  // snake, or -1 when no path reached that diagonal. Row d+1 is written while
  // row d is read, so one array holds the whole search.
  let cap = 257 * 257;
  let trace = new Int32Array(cap);
  // d = 0: the snake from the start.
  let x = 0;
  let y = 0;
  while (aMid[x] === bMid[y]) { x++; y++; }
  trace[0] = x;
  let D = 0;
  let K = 0;
  let found = (x === N && y === M);
  for (let d = 1; !found; d++) {
    const need = (d + 1) * (d + 1);
    if (need > cap) {
      let nc = cap;
      while (nc < need) nc *= 2;
      const nt = new Int32Array(nc);
      nt.set(trace);
      trace = nt;
      cap = nc;
    }
    const tr = trace;
    const prevOff = (d - 1) * (d - 1);
    const curOff = d * d;
    // vCarry holds the previous row's value on diagonal k+1, which is the
    // left neighbour (k-1) of the next cell (k+2): each row value is read once.
    let vCarry = -1;
    let slot = 0;
    for (let k = -d; k <= d; k += 2, slot += 2) {
      // Deletion: one old line past the (d-1)-point on k-1 (vCarry);
      // insertion: one new line past the (d-1)-point on k+1 (read now).
      // A move past either text's end is no candidate; the further into the
      // old text wins, deletion on a tie.
      const vLeft = vCarry;
      const vRight = k < d ? tr[prevOff + slot] : -1;
      vCarry = vRight;
      let xDel = -1;
      let xIns = -1;
      if (vLeft !== -1 && vLeft < N) xDel = vLeft + 1;
      if (vRight !== -1 && (vRight - (k + 1)) < M) xIns = vRight;
      if (xDel === -1 && xIns === -1) {
        tr[curOff + slot] = -1;
        continue;
      }
      let xx = xDel >= xIns ? xDel : xIns;
      let yy = xx - k;
      while (aMid[xx] === bMid[yy]) { xx++; yy++; }
      tr[curOff + slot] = xx;
      if (xx === N && yy === M) {
        D = d;
        K = k;
        found = true;
        break;
      }
    }
  }

  // ---- backtrack the exact script through the trace ----
  // Segments are collected backwards (snake, then the one edit that led to
  // it), then reversed. The move at step d is re-derived from the (d-1) row
  // exactly as the forward search chose it, deletion on a tie.
  const rev = [];
  let d = D;
  let k = K;
  let X = N;
  while (d > 0) {
    const prevOff = (d - 1) * (d - 1);
    let xDel = -1;
    let xIns = -1;
    if (k > -d) {
      const v = trace[prevOff + (k + d - 2)];
      if (v !== -1 && v < N) xDel = v + 1;
    }
    if (k < d) {
      const v = trace[prevOff + (k + d)];
      if (v !== -1 && (v - (k + 1)) < M) xIns = v;
    }
    if (xDel >= xIns) {
      if (X - xDel > 0) rev.push({ kind: KEEP, count: X - xDel });
      rev.push({ kind: DELETE, count: 1 });
      X = trace[prevOff + (k + d - 2)];
      k = k - 1;
    } else {
      if (X - xIns > 0) rev.push({ kind: KEEP, count: X - xIns });
      rev.push({ kind: INSERT, count: 1 });
      X = trace[prevOff + (k + d)];
      k = k + 1;
    }
    d--;
  }
  if (X > 0) rev.push({ kind: KEEP, count: X });
  rev.reverse();
  return rev;
}

/** make.fun's own patch of input.old into input.new, as one string. */
export function run(input) {
  if (input === null || typeof input !== 'object' || typeof input.old !== 'string' || typeof input.new !== 'string') {
    throw new TypeError('makefun-diff: the input is { old, new }, two strings');
  }

  // ---- tokenize + intern ----
  // A text is cut after every '\n' (the only separator; '\r' is part of its
  // line); a last line with no '\n' is a line too; the empty text has none.
  // A line's identity is its text plus whether it ends in '\n', packed as one
  // integer: (part id << 1) | hasNewline, so line equality is int equality.
  const map = new Map();
  const parts = [];
  const intern = (s) => {
    let id = map.get(s);
    if (id === undefined) {
      id = parts.length;
      parts.push(s);
      map.set(s, id);
    }
    return id;
  };
  const linesOf = (text) => {
    const ps = text.split('\n');
    const last = ps.length - 1;
    const out = new Int32Array(last + (ps[last] !== '' ? 1 : 0));
    let w = 0;
    for (let i = 0; i < last; i++) out[w++] = (intern(ps[i]) << 1) | 1;
    if (ps[last] !== '') out[w++] = (intern(ps[last]) << 1) | 0;
    return out;
  };
  const A = linesOf(input.old);
  const B = linesOf(input.new);
  const n = A.length;
  const m = B.length;

  // ---- common prefix, then common suffix of what is left ----
  let prefix = 0;
  while (prefix < n && prefix < m && A[prefix] === B[prefix]) prefix++;
  let suffix = 0;
  while (suffix < n - prefix && suffix < m - prefix && A[n - 1 - suffix] === B[m - 1 - suffix]) suffix++;
  const N = n - suffix - prefix;
  const M = m - suffix - prefix;
  // The middle, sentinel-terminated: aMid[N] = -2 and bMid[M] = -3 are
  // distinct from every line id (>= 0) and from each other, so a snake
  // `while (aMid[xx] === bMid[yy])` stops at either text's end with no
  // bounds checks in the loop.
  const aMid = new Int32Array(N + 1);
  aMid.set(A.subarray(prefix, n - suffix));
  aMid[N] = -2;
  const bMid = new Int32Array(M + 1);
  bMid.set(B.subarray(prefix, m - suffix));
  bMid[M] = -3;

  // ---- Myers's greedy search + backtrack (exact script) ----
  const rev = myersRuns(aMid, bMid, N, M);
  // The middle's runs, with the prefix and suffix keeps around them.
  const runs = [];
  const pushRun = (kind, count) => {
    if (count <= 0) return;
    const last = runs[runs.length - 1];
    if (last !== undefined && last.kind === kind) last.count += count;
    else runs.push({ kind, count });
  };
  pushRun(KEEP, prefix);
  for (const r of rev) pushRun(r.kind, r.count);
  pushRun(KEEP, suffix);

  // ---- change runs: stretches of deletions/insertions between kept lines ----
  const changes = [];
  let o = 0;
  let p = 0;
  let deleted = 0;
  let inserted = 0;
  for (const r of runs) {
    if (r.kind === KEEP) {
      o += r.count;
      p += r.count;
      continue;
    }
    let c = changes[changes.length - 1];
    if (c === undefined || c.o + c.dels !== o || c.p + c.ins !== p) {
      c = { o, p, dels: 0, ins: 0 };
      changes.push(c);
    }
    if (r.kind === DELETE) {
      c.dels += r.count;
      o += r.count;
      deleted += r.count;
    } else {
      c.ins += r.count;
      p += r.count;
      inserted += r.count;
    }
  }

  // ---- hunks: change runs at most 2*CONTEXT kept lines apart share one ----
  const hunks = [];
  for (const c of changes) {
    const h = hunks[hunks.length - 1];
    const prev = h !== undefined ? h[h.length - 1] : undefined;
    if (prev !== undefined && c.o - (prev.o + prev.dels) <= 2 * CONTEXT) h.push(c);
    else hunks.push([c]);
  }

  // ---- render the patch ----
  const written = (op, arr, idx) => {
    const c = arr[idx];
    const s = parts[c >> 1];
    return (c & 1) ? op + s + '\n' : op + s + '\n%\n';
  };
  const out = [`${FORMAT} old=${n} new=${m} hunks=${hunks.length} deleted=${deleted} inserted=${inserted}\n`];
  for (const h of hunks) {
    const first = h[0];
    const last = h[h.length - 1];
    const oldStart = Math.max(0, first.o - CONTEXT);
    const newStart = first.p - (first.o - oldStart);
    const after = Math.min(CONTEXT, n - (last.o + last.dels));
    const oldEnd = last.o + last.dels + after;
    const newEnd = last.p + last.ins + after;
    out.push(`@ ${oldStart + 1} ${oldEnd - oldStart} ${newStart + 1} ${newEnd - newStart}\n`);
    let at = oldStart;
    for (const c of h) {
      for (; at < c.o; at++) out.push(written('=', A, at));
      for (let i = 0; i < c.dels; i++) out.push(written('-', A, c.o + i));
      for (let i = 0; i < c.ins; i++) out.push(written('+', B, c.p + i));
      at = c.o + c.dels;
    }
    for (; at < oldEnd; at++) out.push(written('=', A, at));
  }
  return out.join('');
}
