// Nonogram solver: exact line solving (DP over block placements) to a fixed point, then depth-first search with
// probing. Cells: -1 unknown, 0 empty, 1 filled. Deterministic: no clock, no randomness; search effort is capped by
// counted work, not time.

const UNK = -1, EMP = 0, FIL = 1;

export function parsePuzzle(text) {
  const lines = text.split('\n');
  const [width, height] = lines[0].trim().split(/\s+/).map(Number);
  const clue = (s) => {
    const v = (s ?? '').trim();
    if (v === '' || v === '0') return [];
    return v.split(/\s+/).map(Number).filter((x) => x > 0);
  };
  const rows = [], cols = [];
  for (let r = 0; r < height; r++) rows.push(clue(lines[1 + r]));
  for (let c = 0; c < width; c++) cols.push(clue(lines[1 + height + c]));
  return { width, height, rows, cols };
}

export function solve(p, budget = 4e8) {
  const W = p.width, H = p.height, N = W * H;
  const L = W + H; // lines: 0..H-1 rows, H..H+W-1 cols
  const lineLen = new Int32Array(L), lineClue = [], lineCells = [];
  for (let r = 0; r < H; r++) {
    lineLen[r] = W; lineClue.push(Int32Array.from(p.rows[r]));
    const cells = new Int32Array(W); for (let c = 0; c < W; c++) cells[c] = r * W + c; lineCells.push(cells);
  }
  for (let c = 0; c < W; c++) {
    lineLen[H + c] = H; lineClue.push(Int32Array.from(p.cols[c]));
    const cells = new Int32Array(H); for (let r = 0; r < H; r++) cells[r] = r * W + c; lineCells.push(cells);
  }
  // per line, block j's earliest start lo[j] and latest start ls[j]
  const lineLo = [], lineLs = [];
  for (let li = 0; li < L; li++) {
    const cl = lineClue[li], k = cl.length, n = lineLen[li], lo = new Int32Array(k + 1), ls = new Int32Array(k + 1);
    for (let j = 0, a = 0; j < k; j++) { lo[j] = a; a += cl[j] + 1; }
    for (let j = k - 1, b = n; j >= 0; j--) { ls[j] = b - cl[j]; b = ls[j] - 1; }
    lo[k] = n; ls[k] = n;
    lineLo.push(lo); lineLs.push(ls);
  }
  const grid = new Int8Array(N).fill(UNK);
  const trail = new Int32Array(N); let trailTop = 0;
  let work = 0;

  // scratch buffers sized to the longest line
  const M = Math.max(W, H) + 2, K = Math.max(...lineClue.map((c) => c.length), 0) + 2;
  const vals = new Int8Array(M);
  const emptyPre = new Int32Array(M + 1);
  const fwd = new Uint8Array(K * (M + 1));
  const bwd = new Uint8Array(K * (M + 2));
  const fillDiff = new Int32Array(M + 1);
  const canE = new Uint8Array(M);

  // Line solve: returns -1 on contradiction, else number of cells newly set (pushes them to trail + marks lines).
  function solveLine(li) {
    const n = lineLen[li], cl = lineClue[li], k = cl.length, cells = lineCells[li], lo = lineLo[li], ls = lineLs[li];
    let unknown = 0;
    emptyPre[0] = 0;
    for (let i = 0; i < n; i++) { const v = grid[cells[i]]; vals[i] = v; if (v === UNK) unknown++; emptyPre[i + 1] = emptyPre[i] + (v === EMP ? 1 : 0); }
    work += n + (k + 1) * (n - (k ? lo[k - 1] + cl[k - 1] : 0) + 1);
    const S = n + 1;
    // fwd[j*S+i]: first i cells hold exactly first j blocks, and if j>0 the block ends at or before i (cell i-1 may be the block end)
    fwd.fill(0, 0, (k + 1) * S);
    fwd[0] = 1;
    for (let i = 1; i <= n; i++) fwd[i] = fwd[i - 1] && vals[i - 1] !== FIL ? 1 : 0;
    for (let j = 1; j <= k; j++) {
      const len = cl[j - 1], row = j * S, prow = (j - 1) * S, ub = j < k ? ls[j] : n;
      for (let i = lo[j - 1] + len; i <= ub; i++) {
        let ok = vals[i - 1] !== FIL && fwd[row + i - 1] === 1;
        if (!ok && i >= len) {
          const s = i - len; // block occupies s..i-1
          if (emptyPre[i] - emptyPre[s] === 0) {
            if (s === 0) ok = j === 1;
            else ok = vals[s - 1] !== FIL && fwd[prow + s - 1] === 1;
          }
        }
        fwd[row + i] = ok ? 1 : 0;
      }
    }
    if (!fwd[k * S + n]) return -1;
    // bwd[j*T+i]: cells i..n-1 hold exactly blocks j..k-1
    const T = n + 2;
    bwd.fill(0, 0, (k + 1) * T);
    bwd[k * T + n] = 1;
    for (let i = n - 1; i >= 0; i--) bwd[k * T + i] = bwd[k * T + i + 1] && vals[i] !== FIL ? 1 : 0;
    for (let j = k - 1; j >= 0; j--) {
      const len = cl[j], row = j * T, nrow = (j + 1) * T, lb = lo[j];
      for (let i = ls[j]; i >= lb; i--) {
        let ok = vals[i] !== FIL && bwd[row + i + 1] === 1;
        if (!ok && i + len <= n) {
          const e = i + len;
          if (emptyPre[e] - emptyPre[i] === 0) {
            if (e === n) ok = j === k - 1;
            else ok = vals[e] !== FIL && bwd[nrow + e + 1] === 1;
          }
        }
        bwd[row + i] = ok ? 1 : 0;
      }
    }
    // can be empty: cell i empty with j blocks before and blocks j.. after
    for (let i = 0; i < n; i++) {
      let e = 0;
      if (vals[i] !== FIL) for (let j = 0; j <= k; j++) if (fwd[j * S + i] && bwd[j * T + i + 1]) { e = 1; break; }
      canE[i] = e;
    }
    fillDiff.fill(0, 0, n + 1);
    for (let j = 0; j < k; j++) {
      const len = cl[j];
      for (let s = lo[j], se = ls[j]; s <= se; s++) {
        const e = s + len;
        if (emptyPre[e] - emptyPre[s] !== 0) continue;
        let before;
        if (s === 0) before = j === 0; else before = vals[s - 1] !== FIL && fwd[j * S + s - 1] === 1;
        if (!before) continue;
        let after;
        if (e === n) after = j === k - 1; else after = vals[e] !== FIL && bwd[(j + 1) * T + e + 1] === 1;
        if (!after) continue;
        fillDiff[s]++; fillDiff[e]--;
      }
    }
    let changed = 0, run = 0;
    for (let i = 0; i < n; i++) {
      run += fillDiff[i];
      const canF = run > 0, ce = canE[i] === 1;
      if (!canF && !ce) return -1;
      if (vals[i] === UNK) {
        if (canF && !ce) { set(cells[i], FIL); changed++; }
        else if (!canF && ce) { set(cells[i], EMP); changed++; }
      }
    }
    return changed;
  }

  const probDirty = new Uint8Array(L).fill(1);
  const inQueue = new Uint8Array(L);
  const queue = new Int32Array(L); let qh = 0, qn = 0;
  function push(li) { if (!inQueue[li]) { inQueue[li] = 1; queue[(qh + qn) % L] = li; qn++; } }
  function set(cell, v) {
    grid[cell] = v; trail[trailTop++] = cell;
    const r = (cell / W) | 0, c = cell - r * W;
    push(r); push(H + c); probDirty[r] = 1; probDirty[H + c] = 1;
  }
  function clearQueue() { while (qn > 0) { inQueue[queue[qh]] = 0; qh = (qh + 1) % L; qn--; } }
  function propagate() {
    while (qn > 0) {
      const li = queue[qh]; qh = (qh + 1) % L; qn--; inQueue[li] = 0;
      if (solveLine(li) < 0) { clearQueue(); return false; }
    }
    return true;
  }
  function undo(to) {
    while (trailTop > to) { const cell = trail[--trailTop]; grid[cell] = UNK; const r = (cell / W) | 0; probDirty[r] = 1; probDirty[H + cell - r * W] = 1; }
  }

  for (let li = 0; li < L; li++) push(li);
  // first pass must check every line even when fully unknown
  if (!propagate()) return { grid, solved: false, work };

  function countUnknown() { let u = 0; for (let i = 0; i < N; i++) if (grid[i] === UNK) u++; return u; }

  // Probing: try each value of an unknown cell; a contradiction fixes the other value. Returns false on contradiction
  // of both. Repeats until no probe forces anything (bounded by work).
  function probeRound() {
    // skip[v*N+cell]: probing cell=v is implied by an earlier successful probe this pass (its consequences are a subset)
    const skip = new Uint8Array(2 * N), seenVal = new Int8Array(N), seenAt = new Int32Array(N), fix = [];
    let stamp = 0, progress = true;
    while (progress) {
      progress = false;
      skip.fill(0);
      for (let cell = 0; cell < N; cell++) {
        if (grid[cell] !== UNK) continue;
        if (work > budget) return true;
        const mark = trailTop;
        stamp++;
        let okF = true;
        if (!skip[FIL * N + cell]) {
          set(cell, FIL);
          okF = propagate();
          if (okF) for (let t = mark + 1; t < trailTop; t++) { const c = trail[t]; seenAt[c] = stamp; seenVal[c] = grid[c]; skip[grid[c] * N + c] = 1; }
          undo(mark);
        }
        if (!okF) { set(cell, EMP); if (!propagate()) return false; progress = true; continue; }
        if (skip[EMP * N + cell]) continue;
        set(cell, EMP);
        const okE = propagate();
        fix.length = 0;
        if (okE) for (let t = mark + 1; t < trailTop; t++) { const c = trail[t]; skip[grid[c] * N + c] = 1; if (seenAt[c] === stamp && seenVal[c] === grid[c]) fix.push(c, grid[c]); }
        undo(mark);
        if (!okE) { set(cell, FIL); if (!propagate()) return false; progress = true; continue; }
        // both probes succeeded: cells both agree on are forced (only if the FIL probe ran this pass)
        if (fix.length) {
          for (let i = 0; i < fix.length; i += 2) if (grid[fix[i]] === UNK) set(fix[i], fix[i + 1]);
          if (!propagate()) return false;
          progress = true;
        }
      }
    }
    return true;
  }

  // Per-line fill probability under a uniform choice of the line's valid placements (counting DP), written to
  // probR (rows) / probC (cols) per cell.
  const probR = new Float64Array(N), probC = new Float64Array(N);
  const cf = new Float64Array(K * (M + 1)), cb = new Float64Array(K * (M + 2)), fd = new Float64Array(M + 1);
  function lineProb(li, out) {
    const n = lineLen[li], cl = lineClue[li], k = cl.length, cells = lineCells[li];
    emptyPre[0] = 0;
    for (let i = 0; i < n; i++) { const v = grid[cells[i]]; vals[i] = v; emptyPre[i + 1] = emptyPre[i] + (v === EMP ? 1 : 0); }
    work += n * (k + 1);
    const S = n + 1, T = n + 2;
    cf.fill(0, 0, (k + 1) * S);
    cf[0] = 1;
    for (let i = 1; i <= n; i++) cf[i] = vals[i - 1] !== FIL ? cf[i - 1] : 0;
    for (let j = 1; j <= k; j++) {
      const len = cl[j - 1], row = j * S, prow = (j - 1) * S;
      for (let i = 1; i <= n; i++) {
        let x = vals[i - 1] !== FIL ? cf[row + i - 1] : 0;
        if (i >= len) {
          const s = i - len;
          if (emptyPre[i] - emptyPre[s] === 0) {
            if (s === 0) { if (j === 1) x += 1; }
            else if (vals[s - 1] !== FIL) x += cf[prow + s - 1];
          }
        }
        cf[row + i] = x;
      }
    }
    const total = cf[k * S + n];
    cb.fill(0, 0, (k + 1) * T);
    cb[k * T + n] = 1;
    for (let i = n - 1; i >= 0; i--) cb[k * T + i] = vals[i] !== FIL ? cb[k * T + i + 1] : 0;
    for (let j = k - 1; j >= 0; j--) {
      const len = cl[j], row = j * T, nrow = (j + 1) * T;
      for (let i = n - 1; i >= 0; i--) {
        let x = vals[i] !== FIL ? cb[row + i + 1] : 0;
        if (i + len <= n) {
          const e = i + len;
          if (emptyPre[e] - emptyPre[i] === 0) {
            if (e === n) { if (j === k - 1) x += 1; }
            else if (vals[e] !== FIL) x += cb[nrow + e + 1];
          }
        }
        cb[row + i] = x;
      }
    }
    fd.fill(0, 0, n + 1);
    for (let j = 0; j < k; j++) {
      const len = cl[j];
      for (let s = 0; s + len <= n; s++) {
        const e = s + len;
        if (emptyPre[e] - emptyPre[s] !== 0) continue;
        let before;
        if (s === 0) before = j === 0 ? 1 : 0; else before = vals[s - 1] !== FIL ? cf[j * S + s - 1] : 0;
        if (!before) continue;
        let after;
        if (e === n) after = j === k - 1 ? 1 : 0; else after = vals[e] !== FIL ? cb[(j + 1) * T + e + 1] : 0;
        if (!after) continue;
        const w = before * after;
        fd[s] += w; fd[e] -= w;
      }
    }
    let run = 0;
    for (let i = 0; i < n; i++) { run += fd[i]; out[cells[i]] = total > 0 ? Math.min(1, Math.max(0, run / total)) : 0.5; }
  }

  // choose branching cell + value: the unknown cell whose row and column agree most strongly on one value
  let pickValue = FIL;
  function pickCell() {
    for (let r = 0; r < H; r++) if (probDirty[r]) { probDirty[r] = 0; lineProb(r, probR); }
    for (let c = 0; c < W; c++) if (probDirty[H + c]) { probDirty[H + c] = 0; lineProb(H + c, probC); }
    let best = -1, bestConf = -1;
    for (let i = 0; i < N; i++) {
      if (grid[i] !== UNK) continue;
      const pr = probR[i], pc = probC[i];
      const a = pr * pc, b = (1 - pr) * (1 - pc), s = a + b;
      const conf = s > 0 ? Math.max(a, b) / s : 0.5;
      if (conf > bestConf) { bestConf = conf; best = i; pickValue = a >= b ? FIL : EMP; }
    }
    return best;
  }

  let solved = false;
  function dfs(depth) {
    if (work > budget) return false;
    if (!probeRound()) return false;
    const cell = pickCell();
    if (cell < 0) { solved = true; return true; }
    const first = pickValue;
    for (const v of [first, 1 - first]) {
      const mark = trailTop;
      set(cell, v);
      if (propagate() && dfs(depth + 1)) return true;
      undo(mark);
      clearQueue();
      if (work > budget) return false;
    }
    return false;
  }
  dfs(0);
  return { grid, solved, work, unknown: countUnknown() };
}

export function gridText(p, grid) {
  const out = [];
  for (let r = 0; r < p.height; r++) {
    let s = '';
    for (let c = 0; c < p.width; c++) s += grid[r * p.width + c] === FIL ? '#' : '.';
    out.push(s);
  }
  return out.join('\n') + '\n';
}
