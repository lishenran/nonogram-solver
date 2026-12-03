import { mkdirSync, readdirSync, readFileSync, writeFileSync } from 'node:fs';
import { join } from 'node:path';
const I = process.env.MAKEFUN_INPUT_DIR ?? '/input';
const O = process.env.MAKEFUN_OUTPUT_DIR ?? '/output';
// cell values: 0 unknown, 1 filled, 2 empty

// Shared scratch buffers for line DP (lineSolve / enumPlacements never nest).
let SF = new Uint8Array(0), SG = new Uint8Array(0);
let SCF = new Uint8Array(0), SCE = new Uint8Array(0), SFO = new Uint8Array(0);
let SPR = new Int32Array(0), SPF = new Int32Array(0);
function prep(clue, idx, g) {
  const n = idx.length, k = clue.length, W = k + 1;
  const need = (n + 1) * W;
  if (SF.length < need) { SF = new Uint8Array(need); SG = new Uint8Array(need); }
  if (SCF.length < n) {
    SCF = new Uint8Array(n); SCE = new Uint8Array(n); SFO = new Uint8Array(n);
    SPR = new Int32Array(n + 1); SPF = new Int32Array(n + 1);
  }
  for (let i = 0; i < n; i++) {
    const v = g[idx[i]];
    SCF[i] = v !== 2 ? 1 : 0;
    SCE[i] = v !== 1 ? 1 : 0;
  }
  SPR[0] = 0; SPF[0] = 0;
  for (let i = 0; i < n; i++) {
    SPR[i + 1] = SPR[i] + (SCF[i] ? 0 : 1);
    SPF[i + 1] = SPF[i] + (g[idx[i]] === 1 ? 1 : 0);
  }
  SF.fill(0, 0, need); SG.fill(0, 0, need);
  SF[0] = 1;
  for (let i = 1; i <= n; i++) SF[i * W] = (SF[(i - 1) * W] && SCE[i - 1]) ? 1 : 0;
  for (let b = 1; b <= k; b++) {
    const L = clue[b - 1];
    for (let i = 1; i <= n; i++) {
      let v = (SF[(i - 1) * W + b] && SCE[i - 1]) ? 1 : 0;
      if (!v && i >= L) {
        const s = i - L;
        if (SPR[i] - SPR[s] === 0 && (s === 0 ? b === 1 : (SF[(s - 1) * W + (b - 1)] && SCE[s - 1]))) v = 1;
      }
      SF[i * W + b] = v;
    }
  }
  SG[n * W + k] = 1;
  for (let i = n - 1; i >= 0; i--) SG[i * W + k] = (SG[(i + 1) * W + k] && SCE[i]) ? 1 : 0;
  for (let b = k - 1; b >= 0; b--) {
    const L = clue[b];
    for (let i = n - 1; i >= 0; i--) {
      let v = (SG[(i + 1) * W + b] && SCE[i]) ? 1 : 0;
      if (!v && i + L <= n) {
        const e = i + L;
        if (SPR[e] - SPR[i] === 0 && (e === n ? b === k - 1 : (SG[(e + 1) * W + (b + 1)] && SCE[e]))) v = 1;
      }
      SG[i * W + b] = v;
    }
  }
  return { n, k, W, feasible: !!SF[n * W + k] };
}

// Solve one line. Sets forced cells, appends changed grid indices to out.
// Returns -1 contradiction, 0 no change, 1 changed.
function lineSolve(clue, idx, g, out) {
  const { n, k, W, feasible } = prep(clue, idx, g);
  if (!feasible) return -1;
  SFO.fill(0, 0, n);
  for (let b = 0; b < k; b++) {
    const L = clue[b];
    for (let s = 0; s + L <= n; s++) {
      if (SPR[s + L] - SPR[s] > 0) continue;
      if (s === 0 ? b !== 0 : !(SF[(s - 1) * W + b] && SCE[s - 1])) continue;
      const e = s + L;
      if (e === n ? b !== k - 1 : !(SG[(e + 1) * W + (b + 1)] && SCE[e])) continue;
      for (let j = s; j < e; j++) SFO[j] = 1;
    }
  }
  let changed = 0;
  for (let j = 0; j < n; j++) {
    let emptyOK = 0;
    for (let b = 0; b <= k; b++) {
      if (SF[j * W + b] && SG[(j + 1) * W + b]) { emptyOK = 1; break; }
    }
    const v = g[idx[j]];
    if (SFO[j] && !emptyOK) {
      if (v === 0) { g[idx[j]] = 1; out.push(idx[j]); changed = 1; }
      else if (v === 2) return -1;
    } else if (!SFO[j] && emptyOK) {
      if (v === 0) { g[idx[j]] = 2; out.push(idx[j]); changed = 1; }
      else if (v === 1) return -1;
    } else if (!SFO[j] && !emptyOK) return -1;
  }
  return changed;
}

let SCO = new Uint8Array(0);
// Count consistent placements of a line, capped at cap.
function countPlacements(clue, idx, g, cap) {
  const { n, k, W } = prep(clue, idx, g);
  const need = (n + 1) * W;
  if (SCO.length < need) SCO = new Uint8Array(need);
  SCO.fill(0, 0, need);
  SCO[0] = 1;
  for (let i = 1; i <= n; i++) SCO[i * W] = (SCO[(i - 1) * W] && SCE[i - 1]) ? 1 : 0;
  for (let b = 1; b <= k; b++) {
    const L = clue[b - 1];
    for (let i = 1; i <= n; i++) {
      let v = (SCO[(i - 1) * W + b] && SCE[i - 1]) ? SCO[(i - 1) * W + b] : 0;
      if (i >= L) {
        const s = i - L;
        if (SPR[i] - SPR[s] === 0 && (s === 0 ? b === 1 : (SCO[(s - 1) * W + (b - 1)] && SCE[s - 1]))) {
          v += s === 0 ? 1 : SCO[(s - 1) * W + (b - 1)];
          if (v > cap) v = cap;
        }
      }
      SCO[i * W + b] = v;
    }
  }
  return SCO[n * W + k];
}

// Enumerate a line's consistent placements (Uint8Array per placement,
// 1 filled, 0 empty), up to cap. Returns null when there are more than cap.
function enumPlacements(clue, idx, g, cap) {
  const { n, k, W, feasible } = prep(clue, idx, g);
  if (!feasible) return [];
  const starts = new Int32Array(k);
  const out = [];
  let over = false;
  function dfs(b, pos) {
    if (over) return;
    if (out.length >= cap) { over = true; return; }
    if (b === k) {
      const tail = pos > n ? n : pos;
      if (SPF[n] - SPF[tail] === 0) {
        const p = new Uint8Array(n);
        for (let bb = 0; bb < k; bb++) {
          for (let j = starts[bb]; j < starts[bb] + clue[bb]; j++) p[j] = 1;
        }
        out.push(p);
      }
      return;
    }
    const L = clue[b];
    for (let s = pos; s + L <= n; s++) {
      if (over) return;
      if (SPF[s] - SPF[pos] > 0) break;
      if (SPR[s + L] - SPR[s] > 0) continue;
      const e = s + L;
      if (e < n) {
        if (!SCE[e]) continue;
        if (!SG[(e + 1) * W + (b + 1)]) continue;
      } else if (b !== k - 1) continue;
      starts[b] = s;
      dfs(b + 1, e + 1);
    }
  }
  dfs(0, 0);
  return over ? null : out;
}

function solvePuzzle(W, H, rowClues, colClues, budget) {
  const g = new Int8Array(W * H);
  const rowIdx = [], colIdx = [];
  for (let y = 0; y < H; y++) {
    const a = [];
    for (let x = 0; x < W; x++) a.push(y * W + x);
    rowIdx.push(a);
  }
  for (let x = 0; x < W; x++) {
    const a = [];
    for (let y = 0; y < H; y++) a.push(y * W + x);
    colIdx.push(a);
  }
  let nodes = 0;
  let budgetOut = false;
  function propagate(grid, dirty) {
    const inQ = new Uint8Array(H + W);
    const q = dirty.slice();
    for (const l of q) inQ[l] = 1;
    let head = 0;
    const changed = [];
    while (head < q.length) {
      const l = q[head++];
      inQ[l] = 0;
      changed.length = 0;
      const r = l < H
        ? lineSolve(rowClues[l], rowIdx[l], grid, changed)
        : lineSolve(colClues[l - H], colIdx[l - H], grid, changed);
      if (r < 0) return -1;
      if (r > 0) {
        for (const cell of changed) {
          const y = (cell / W) | 0, x = cell % W;
          const other = l < H ? H + x : y;
          if (!inQ[other]) { inQ[other] = 1; q.push(other); }
        }
      }
    }
    return 0;
  }
  // One round of failed-literal probing on the most constrained line:
  // for each unknown cell, try both values with propagation; a value that
  // contradicts forces the other. Returns -1 contradiction, 0 nothing, 1 changed.
  // Full-grid failed-literal probing, used once at the root before search:
  // try both values for every unknown cell; a value that contradicts forces
  // the other. Bounded by a deterministic attempt count. Stops early when a
  // round forces almost nothing (probing is not paying for this puzzle).
  function rootProbe(grid, attemptCap) {
    let attempts = 0;
    for (let round = 0; round < 3; round++) {
      const forced = [];
      for (let cell = 0; cell < W * H; cell++) {
        if (grid[cell] !== 0) continue;
        if (attempts >= attemptCap) break;
        const y = (cell / W) | 0, x = cell % W;
        let badFilled = false, badEmpty = false;
        for (const val of [1, 2]) {
          if (attempts >= attemptCap) break;
          attempts++;
          const g2 = grid.slice();
          g2[cell] = val;
          if (propagate(g2, [y, H + x]) < 0) {
            if (val === 1) badFilled = true; else badEmpty = true;
          }
        }
        if (badFilled && badEmpty) return -1;
        if (badFilled) forced.push([cell, 2]);
        else if (badEmpty) forced.push([cell, 1]);
      }
      if (forced.length === 0) return 0;
      if (forced.length < 20) return 0;
      const dirty = [];
      for (const [cell, val] of forced) {
        grid[cell] = val;
        const y = (cell / W) | 0, x = cell % W;
        dirty.push(y, H + x);
      }
      if (propagate(grid, dirty) < 0) return -1;
      let unk = 0;
      for (let i = 0; i < W * H; i++) if (grid[i] === 0) unk++;
      console.error(`rootProbe round=${round} forced=${forced.length} unknowns=${unk} attempts=${attempts}`);
      if (unk === 0) return 1;
    }
    return 0;
  }
  function search(grid) {
    if (nodes >= budget) { budgetOut = true; return -1; }
    let bestLine = -1, bestCount = 9;
    for (let l = 0; l < H + W; l++) {
      const idx = l < H ? rowIdx[l] : colIdx[l - H];
      let unk = 0;
      for (let i = 0; i < idx.length; i++) if (grid[idx[i]] === 0) { unk++; break; }
      if (unk === 0) continue;
      const c = countPlacements(l < H ? rowClues[l] : colClues[l - H], idx, grid, 8);
      if (c === 0) return 0;
      if (c < bestCount) {
        bestCount = c; bestLine = l;
        if (c === 2) break;
      }
    }
    if (bestLine < 0) return 1;
    const clue = bestLine < H ? rowClues[bestLine] : colClues[bestLine - H];
    const idx = bestLine < H ? rowIdx[bestLine] : colIdx[bestLine - H];
    const pls = enumPlacements(clue, idx, grid, 8);
    if (pls && pls.length > 0) {
      nodes++;
      const perp = [];
      if (bestLine < H) { for (let x = 0; x < W; x++) perp.push(H + x); }
      else { for (let y = 0; y < H; y++) perp.push(y); }
      for (const p of pls) {
        const g2 = grid.slice();
        for (let i = 0; i < idx.length; i++) g2[idx[i]] = p[i] ? 1 : 2;
        if (propagate(g2, perp) < 0) continue;
        const r = search(g2);
        if (r === 1) { grid.set(g2); return 1; }
        if (r === -1) return -1;
      }
      return 0;
    }
    let cell = -1;
    for (let i = 0; i < idx.length; i++) {
      if (grid[idx[i]] === 0) { cell = idx[i]; break; }
    }
    nodes++;
    const y = (cell / W) | 0, x = cell % W;
    for (const val of [1, 2]) {
      const g2 = grid.slice();
      g2[cell] = val;
      if (propagate(g2, [y, H + x]) < 0) continue;
      const r = search(g2);
      if (r === 1) { grid.set(g2); return 1; }
      if (r === -1) return -1;
    }
    return 0;
  }
  const all = [];
  for (let l = 0; l < H + W; l++) all.push(l);
  if (propagate(g, all) < 0) return { grid: g, solved: false, nodes, budgetOut };
  if (W * H <= 3000 && rootProbe(g, 8000) < 0) return { grid: g, solved: false, nodes, budgetOut };
  const r = search(g);
  return { grid: g, solved: r === 1, nodes, budgetOut };
}

const ids = readdirSync(I).sort();
const jobs = [];
for (const id of ids) {
  const lines = readFileSync(join(I, id, 'puzzle.txt'), 'utf8').trimEnd().split('\n');
  const [W, H] = lines[0].split(' ').map(Number);
  const rowClues = lines.slice(1, 1 + H).map(l => l === '0' ? [] : l.split(' ').map(Number));
  const colClues = lines.slice(1 + H, 1 + H + W).map(l => l === '0' ? [] : l.split(' ').map(Number));
  jobs.push({ id, W, H, rowClues, colClues });
}
jobs.sort((a, b) => (a.W * a.H - b.W * b.H) || (a.id < b.id ? -1 : 1));
for (const j of jobs) {
  const cells = j.W * j.H;
  // Node budget by size: the wall is 60 s for the whole set, so no single
  // puzzle may eat it (work-count budgets only, never the clock). Hard
  // puzzles need far more nodes than any budget can give (practice i005 is
  // still unsolved at 50,000 nodes), so keep budgets small and let every
  // puzzle get an attempt; the set must finish well under 60 s on its own.
  const budget = cells <= 900 ? 2000 : cells <= 2500 ? 2000 : 800;
  const { grid, solved, nodes, budgetOut } = solvePuzzle(j.W, j.H, j.rowClues, j.colClues, budget);
  const rows = [];
  for (let y = 0; y < j.H; y++) {
    let s = '';
    for (let x = 0; x < j.W; x++) s += grid[y * j.W + x] === 1 ? '#' : '.';
    rows.push(s);
  }
  mkdirSync(join(O, j.id), { recursive: true });
  writeFileSync(join(O, j.id, 'solution.txt'), rows.join('\n') + '\n');
  console.error(`${j.id} ${j.W}x${j.H} solved=${solved} nodes=${nodes} budgetOut=${budgetOut}`);
}
