// solve.js — a faster drop-in for makefun-diff 1.0.0.
//
// The patch rule (from the competition spec): split each text into lines
// after every "\n", trim the common prefix and suffix, run Myers's greedy
// search over the middle with make.fun's tie-break (furthest into the old
// text; deletion wins a tie; no edge pruning; never past either end), then
// render hunks with 3 lines of context, runs at most 6 kept lines apart
// sharing a hunk, deletions before insertions, "%" after a line with no
// trailing newline.
//
// Speed versus the reference comes from three changes: lines are interned
// to small integers once (the snakes then compare ints, not strings), the
// search keeps only the furthest x per diagonal in flat Int32Arrays (no
// path object per step — the script is recovered by walking the stored
// tables back), and the patch is built from integer runs without
// re-splitting any line.

const KEEP = 0;
const DELETE = 1;
const INSERT = 2;

/** The patch's first word. */
export const FORMAT = 'makefun-diff/1';

/** The kept lines a hunk shows before and after each change run. */
export const CONTEXT = 3;

export function run(input) {
  if (input === null || typeof input !== 'object' || typeof input.old !== 'string' || typeof input.new !== 'string') {
    throw new TypeError('makefun-diff: the input is { old, new }, two strings');
  }
  const oldText = input.old;
  const newText = input.new;

  // ---- tokenize + intern ----------------------------------------------
  // split('\n') cuts after every newline; a trailing '' part means the
  // text ended in one and is dropped, so the last kept line has no '\n'.
  const oldParts = oldText.split('\n');
  const newParts = newText.split('\n');
  const oldN = oldParts.length - (oldParts[oldParts.length - 1] === '' ? 1 : 0);
  const newN = newParts.length - (newParts[newParts.length - 1] === '' ? 1 : 0);
  const oldEndsNl = oldText.length > 0 && oldText.charCodeAt(oldText.length - 1) === 10;
  const newEndsNl = newText.length > 0 && newText.charCodeAt(newText.length - 1) === 10;

  // One id per distinct (line, has-newline) pair, shared by both texts, so
  // line equality is one integer compare. Two maps because "abc\n" and
  // "abc" (same text, no newline) are different lines.
  const mapNl = new Map();
  const mapNoNl = new Map();
  let nextId = 0;
  const oldIds = new Int32Array(oldN);
  for (let i = 0; i < oldN; i++) {
    const m = (i < oldN - 1 || oldEndsNl) ? mapNl : mapNoNl;
    const part = oldParts[i];
    let id = m.get(part);
    if (id === undefined) { id = nextId++; m.set(part, id); }
    oldIds[i] = id;
  }
  const newIds = new Int32Array(newN);
  for (let i = 0; i < newN; i++) {
    const m = (i < newN - 1 || newEndsNl) ? mapNl : mapNoNl;
    const part = newParts[i];
    let id = m.get(part);
    if (id === undefined) { id = nextId++; m.set(part, id); }
    newIds[i] = id;
  }

  // ---- common prefix, then common suffix of what is left ---------------
  let prefix = 0;
  while (prefix < oldN && prefix < newN && oldIds[prefix] === newIds[prefix]) prefix++;
  let suffix = 0;
  while (suffix < oldN - prefix && suffix < newN - prefix && oldIds[oldN - 1 - suffix] === newIds[newN - 1 - suffix]) suffix++;

  const a = oldIds.subarray(prefix, oldN - suffix);
  const b = newIds.subarray(prefix, newN - suffix);
  const n = a.length;
  const m = b.length;

  // ---- Myers over the middle -------------------------------------------
  // vs[d][k + d] holds x + 1 after d edits on diagonal k (0 = no path),
  // x the old lines consumed. The search is the reference's step for step:
  // furthest x wins, deletion on a tie, no pruning, never past an end.
  const vs = [];
  let D = 0;
  let kFinal = 0;
  {
    let x = 0;
    while (x < n && x < m && a[x] === b[x]) x++;
    const v0 = new Int32Array(1);
    v0[0] = x + 1;
    vs.push(v0);
    if (x < n || x < m) {
      outer: for (let d = 1; d <= n + m; d++) {
        const vd = new Int32Array(2 * d + 1);
        const prev = vs[d - 1];
        // k = -d: only an insertion can reach it, from diagonal -d + 1.
        {
          const vp = prev[0];
          if (vp > 0 && vp + d - 2 < m) {
            let xx = vp - 1;
            let yy = xx + d;
            while (xx < n && yy < m && a[xx] === b[yy]) { xx++; yy++; }
            vd[0] = xx + 1;
            if (xx === n && yy === m) { D = d; kFinal = -d; break outer; }
          } else {
            vd[0] = 0;
          }
        }
        // Interior diagonals: both neighbours exist in prev, so no
        // bounds checks — j = (k + d) / 2 runs 1..d-1, k = 2j - d.
        for (let j = 1; j < d; j++) {
          const k = 2 * j - d;
          const vm = prev[2 * j - 2];
          const vp = prev[2 * j];
          const canR = vm > 0 && vm - 1 < n;
          const canA = vp > 0 && vp - 2 * j + d - 2 < m;
          let xs;
          if (canR) {
            xs = vm; // x after a deletion step (x of the k-1 path, + 1)
            if (canA && vp - 1 > xs) xs = vp - 1; // insertion reaches further
          } else if (canA) {
            xs = vp - 1; // x after an insertion step (unchanged)
          } else {
            vd[2 * j] = 0;
            continue;
          }
          let xx = xs;
          let yy = xs - k;
          while (xx < n && yy < m && a[xx] === b[yy]) { xx++; yy++; }
          vd[2 * j] = xx + 1;
          if (xx === n && yy === m) { D = d; kFinal = k; break outer; }
        }
        // k = d: only a deletion can reach it, from diagonal d - 1.
        {
          const vm = prev[2 * d - 2];
          if (vm > 0 && vm - 1 < n) {
            let xx = vm;
            let yy = xx - d;
            while (xx < n && yy < m && a[xx] === b[yy]) { xx++; yy++; }
            vd[2 * d] = xx + 1;
            if (xx === n && yy === m) { D = d; kFinal = d; break outer; }
          } else {
            vd[2 * d] = 0;
          }
        }
        vs.push(vd);
      }
    }
  }

  // ---- walk the stored tables back into runs ---------------------------
  // Segments are collected newest-first, then reversed; adjacent segments
  // of one kind merge, which is exactly how the reference's path
  // components grow (one edit merges into a run of its kind, one snake
  // becomes one kept run, a zero-length snake becomes nothing).
  const segs = [];
  if (D === 0) {
    if (n > 0) segs.push([KEEP, n]);
  } else {
    let k = kFinal;
    let xx = n;
    for (let d = D; d >= 1; d--) {
      const prev = vs[d - 1];
      const plen = prev.length;
      const iM = k + d - 2;
      const iP = k + d;
      const vm = iM >= 0 && iM < plen ? prev[iM] : 0;
      const vp = iP >= 0 && iP < plen ? prev[iP] : 0;
      const canR = vm > 0 && vm - 1 < n;
      const canA = vp > 0 && vp - k - 2 < m;
      let del;
      let xStart;
      let prevX;
      if (canR && (!canA || vm >= vp - 1)) {
        del = true;
        xStart = vm;
        prevX = vm - 1;
      } else {
        del = false;
        xStart = vp - 1;
        prevX = vp - 1;
      }
      const snake = xx - xStart;
      if (snake > 0) segs.push([KEEP, snake]);
      segs.push([del ? DELETE : INSERT, 1]);
      xx = prevX;
      k += del ? -1 : 1;
    }
    if (xx > 0) segs.push([KEEP, xx]);
  }
  // Full runs: the kept prefix, the middle runs, the kept suffix.
  const runs = [];
  if (prefix > 0) runs.push([KEEP, prefix]);
  for (let i = segs.length - 1; i >= 0; i--) {
    const s = segs[i];
    const last = runs[runs.length - 1];
    if (last !== undefined && last[0] === s[0]) last[1] += s[1];
    else runs.push([s[0], s[1]]);
  }
  if (suffix > 0) {
    const last = runs[runs.length - 1];
    if (last !== undefined && last[0] === KEEP) last[1] += suffix;
    else runs.push([KEEP, suffix]);
  }

  // ---- change runs, hunks, patch ---------------------------------------
  const changes = [];
  let o = 0;
  let p = 0;
  let deleted = 0;
  let inserted = 0;
  for (let r = 0; r < runs.length; r++) {
    const kind = runs[r][0];
    const count = runs[r][1];
    if (kind === KEEP) {
      o += count;
      p += count;
      continue;
    }
    let c = changes[changes.length - 1];
    if (c === undefined || c.o + c.dels !== o || c.p + c.ins !== p) {
      c = { o, p, dels: 0, ins: 0 };
      changes.push(c);
    }
    if (kind === DELETE) {
      c.dels += count;
      o += count;
      deleted += count;
    } else {
      c.ins += count;
      p += count;
      inserted += count;
    }
  }

  const hunks = [];
  for (let i = 0; i < changes.length; i++) {
    const c = changes[i];
    const h = hunks[hunks.length - 1];
    const prev = h !== undefined ? h[h.length - 1] : undefined;
    if (prev !== undefined && c.o - (prev.o + prev.dels) <= 2 * CONTEXT) h.push(c);
    else hunks.push([c]);
  }

  const hasNlOld = (i) => i < oldN - 1 || oldEndsNl;
  const hasNlNew = (i) => i < newN - 1 || newEndsNl;
  const out = [`${FORMAT} old=${oldN} new=${newN} hunks=${hunks.length} deleted=${deleted} inserted=${inserted}\n`];
  for (let hi = 0; hi < hunks.length; hi++) {
    const h = hunks[hi];
    const first = h[0];
    const last = h[h.length - 1];
    const oldStart = Math.max(0, first.o - CONTEXT);
    const newStart = first.p - (first.o - oldStart);
    const after = Math.min(CONTEXT, oldN - (last.o + last.dels));
    const oldEnd = last.o + last.dels + after;
    const newEnd = last.p + last.ins + after;
    out.push(`@ ${oldStart + 1} ${oldEnd - oldStart} ${newStart + 1} ${newEnd - newStart}\n`);
    let at = oldStart;
    for (let ci = 0; ci < h.length; ci++) {
      const c = h[ci];
      for (; at < c.o; at++) {
        out.push('=', oldParts[at]);
        if (hasNlOld(at)) out.push('\n');
        else out.push('\n%\n');
      }
      for (let i = 0; i < c.dels; i++) {
        out.push('-', oldParts[c.o + i]);
        if (hasNlOld(c.o + i)) out.push('\n');
        else out.push('\n%\n');
      }
      for (let i = 0; i < c.ins; i++) {
        out.push('+', newParts[c.p + i]);
        if (hasNlNew(c.p + i)) out.push('\n');
        else out.push('\n%\n');
      }
      at = c.o + c.dels;
    }
    for (; at < oldEnd; at++) {
      out.push('=', oldParts[at]);
      if (hasNlOld(at)) out.push('\n');
      else out.push('\n%\n');
    }
  }
  return out.join('');
}
