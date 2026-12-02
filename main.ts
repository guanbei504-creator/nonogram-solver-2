// Nonogram solver, written from scratch for make.fun nonogram-solver-01.
// Approach: exact DP line solving to a fixed point, then depth-first search
// branching on whole lines (enumerate the placements of the line with the
// fewest feasible placements; fall back to a single cell when a line has too
// many). Any grid satisfying every clue counts, so the search stops at the
// first solution found. All budgets are counted in work (line solves and
// search nodes), never in wall-clock time, so two runs write identical bytes.
// Plain JavaScript in a .ts file: Node 22 runs it as-is.
import { mkdirSync, readdirSync, readFileSync, writeFileSync } from 'node:fs';
import { join } from 'node:path';

const UNKNOWN = 0;
const FILLED = 1;
const EMPTY = 2;

// ---------------------------------------------------------------- parsing
function parsePuzzle(text) {
  const lines = text.trim().split('\n');
  const wh = lines[0].trim().split(/\s+/).map(Number);
  const width = wh[0];
  const height = wh[1];
  const clue = (l) => (l.trim() === '0' ? [] : l.trim().split(/\s+/).map(Number));
  const rows = [];
  const cols = [];
  for (let y = 0; y < height; y++) rows.push(clue(lines[1 + y]));
  for (let x = 0; x < width; x++) cols.push(clue(lines[1 + height + x]));
  return { width, height, rows, cols };
}

// ------------------------------------------------------- exact line solver
// solveLine(line, clue, out): every placement of the blocks consistent with
// the known cells is weighed by forward/backward DP; cells forced in all of
// them are written to out. Returns false when no placement fits.
// Scratch buffers are reused across calls (single-threaded, never re-entrant).
const SL_MAXL = 80;
const SL_MAXK = 48;
const slPreE = new Int32Array(SL_MAXL + 1);
const slPreF = new Int32Array(SL_MAXL + 1);
const slFwd = new Uint8Array(SL_MAXK * (SL_MAXL + 1));
const slBwd = new Uint8Array(SL_MAXK * (SL_MAXL + 2));
const slCanE = new Uint8Array(SL_MAXL);
const slFill = new Int32Array(SL_MAXL + 1);
function solveLine(line, clue, out) {
  const L = line.length;
  const k = clue.length;
  // Boundary cells fwd[j][0] (j>=1) and bwd[j][L] (j<k) are never written by
  // the DP loops below, so clear the scratch first: stale values from a
  // previous call with a different length would invent phantom placements.
  slFwd.fill(0);
  slBwd.fill(0);
  const preE = slPreE;
  const preF = slPreF;
  preE[0] = 0;
  preF[0] = 0;
  for (let i = 0; i < L; i++) {
    preE[i + 1] = preE[i] + (line[i] === EMPTY ? 1 : 0);
    preF[i + 1] = preF[i] + (line[i] === FILLED ? 1 : 0);
  }
  // fwd[j][i]: first j blocks fit inside the prefix [0, i).
  const W1 = L + 1;
  const fwd = slFwd;
  for (let i = 0; i <= L; i++) fwd[i] = preF[i] === 0 ? 1 : 0;
  for (let j = 1; j <= k; j++) {
    const len = clue[j - 1];
    const base = j * W1;
    const prev = (j - 1) * W1;
    for (let i = 1; i <= L; i++) {
      let ok = 0;
      if (fwd[base + i - 1] && line[i - 1] !== FILLED) ok = 1;
      else {
        const s2 = i - len;
        if (s2 >= 0 && preE[i] - preE[s2] === 0) {
          if (j === 1) { if (fwd[s2]) ok = 1; }
          else if (s2 >= 1 && line[s2 - 1] !== FILLED && fwd[prev + s2 - 1]) ok = 1;
        }
      }
      fwd[base + i] = ok;
    }
  }
  if (!fwd[k * W1 + L]) return false;

  // bwd[j][i]: blocks j..k-1 fit inside the suffix [i, L).
  const W2 = L + 2;
  const bwd = slBwd;
  for (let i = 0; i <= L; i++) bwd[k * W2 + i] = preF[L] - preF[i] === 0 ? 1 : 0;
  for (let j = k - 1; j >= 0; j--) {
    const len = clue[j];
    const base = j * W2;
    const next = (j + 1) * W2;
    for (let i = L - 1; i >= 0; i--) {
      let ok = 0;
      if (line[i] !== FILLED && bwd[base + i + 1]) ok = 1;
      else {
        const e = i + len;
        if (e <= L && preE[e] - preE[i] === 0) {
          if (j === k - 1) { if (bwd[k * W2 + e]) ok = 1; }
          else if (e < L && line[e] !== FILLED && bwd[next + e + 1]) ok = 1;
        }
      }
      bwd[base + i] = ok;
    }
  }

  const canE = slCanE;
  for (let c = 0; c < L; c++) {
    if (line[c] === FILLED) { canE[c] = 0; continue; }
    let v = 0;
    for (let j = 0; j <= k; j++) {
      if (fwd[j * W1 + c] && bwd[j * W2 + c + 1]) { v = 1; break; }
    }
    canE[c] = v;
  }
  const fillMark = slFill;
  for (let i = 0; i <= L; i++) fillMark[i] = 0;
  for (let j = 0; j < k; j++) {
    const len = clue[j];
    for (let s2 = 0; s2 + len <= L; s2++) {
      if (preE[s2 + len] - preE[s2] !== 0) continue;
      const left = j === 0 ? !!fwd[s2] : (s2 >= 1 && line[s2 - 1] !== FILLED && !!fwd[j * W1 + s2 - 1]);
      if (!left) continue;
      const e = s2 + len;
      const right = j === k - 1 ? !!bwd[k * W2 + e] : (e < L && line[e] !== FILLED && !!bwd[(j + 1) * W2 + e + 1]);
      if (!right) continue;
      fillMark[s2]++;
      fillMark[e]--;
    }
  }
  let run = 0;
  for (let c = 0; c < L; c++) {
    run += fillMark[c];
    const f = run > 0;
    const e = canE[c] === 1;
    if (!f && !e) return false;
    out[c] = f && e ? UNKNOWN : f ? FILLED : EMPTY;
  }
  return true;
}

// ------------------------------------------------------------ propagation
// Propagate line solving to a fixed point, starting from the dirty lines
// given (all of them when null). Returns 'solved' | 'stuck' |
// 'contradiction' | 'budget'. ctx counts line solves against ctx.budget.
// A grid with no unknown cell left is only solved after every line is
// re-checked: a line can become full through other lines' writes without
// ever being solved itself.
function lineClueOk(cells, clue) {
  const got = [];
  let run = 0;
  for (let i = 0; i < cells.length; i++) {
    if (cells[i] === FILLED) run++;
    else if (run > 0) { got.push(run); run = 0; }
  }
  if (run > 0) got.push(run);
  if (got.length !== clue.length) return false;
  for (let i = 0; i < got.length; i++) if (got[i] !== clue[i]) return false;
  return true;
}
function verifyGrid(p, grid) {
  const W = p.width;
  const H = p.height;
  const buf = new Int8Array(Math.max(W, H));
  for (let y = 0; y < H; y++) {
    for (let x = 0; x < W; x++) buf[x] = grid[y * W + x];
    if (!lineClueOk(buf.subarray(0, W), p.rows[y])) return false;
  }
  for (let x = 0; x < W; x++) {
    for (let y = 0; y < H; y++) buf[y] = grid[y * W + x];
    if (!lineClueOk(buf.subarray(0, H), p.cols[x])) return false;
  }
  return true;
}
function propagate(p, grid, ctx, dirtyR, dirtyC) {
  const W = p.width;
  const H = p.height;
  const rowDirty = dirtyR ?? new Uint8Array(H).fill(1);
  const colDirty = dirtyC ?? new Uint8Array(W).fill(1);
  const rowBuf = new Int8Array(W);
  const rowOut = new Int8Array(W);
  const colBuf = new Int8Array(H);
  const colOut = new Int8Array(H);
  for (;;) {
    let moved = false;
    for (let y = 0; y < H; y++) {
      if (!rowDirty[y]) continue;
      rowDirty[y] = 0;
      let unk = 0;
      for (let x = 0; x < W; x++) {
        rowBuf[x] = grid[y * W + x];
        if (rowBuf[x] === UNKNOWN) unk++;
      }
      if (unk === 0) continue;
      if (++ctx.work > ctx.budget) return 'budget';
      if (!solveLine(rowBuf, p.rows[y], rowOut)) return 'contradiction';
      for (let x = 0; x < W; x++) {
        if (rowOut[x] !== rowBuf[x]) {
          grid[y * W + x] = rowOut[x];
          colDirty[x] = 1;
          moved = true;
        }
      }
    }
    for (let x = 0; x < W; x++) {
      if (!colDirty[x]) continue;
      colDirty[x] = 0;
      let unk = 0;
      for (let y = 0; y < H; y++) {
        colBuf[y] = grid[y * W + x];
        if (colBuf[y] === UNKNOWN) unk++;
      }
      if (unk === 0) continue;
      if (++ctx.work > ctx.budget) return 'budget';
      if (!solveLine(colBuf, p.cols[x], colOut)) return 'contradiction';
      for (let y = 0; y < H; y++) {
        if (colOut[y] !== colBuf[y]) {
          grid[y * W + x] = colOut[y];
          rowDirty[y] = 1;
          moved = true;
        }
      }
    }
    if (!moved) break;
  }
  for (let i = 0; i < grid.length; i++) if (grid[i] === UNKNOWN) return 'stuck';
  return verifyGrid(p, grid) ? 'solved' : 'contradiction';
}

// ------------------------------------------------------------------ search
// Budget per puzzle, by cell count. Calibrated on the practice set plus
// freshly drawn sets of the same generator; the whole 10-puzzle run stays
// far inside the 60 s wall on this machine and in the sandbox.
// Budgets are counted in work (line solves) and search nodes, never in
// wall-clock time, so two runs write identical bytes.
function budgetFor(p) {
  const n = p.width * p.height;
  if (n <= 700) return { work: 30000, nodes: 1000 };
  if (n <= 1500) return { work: 60000, nodes: 2000 };
  if (n <= 2600) return { work: 300000, nodes: 4000 };
  return { work: 40000, nodes: 6000 };
}

// One cell tried one way, on a copy, propagated from its own row+column.
function trialCell(p, grid, cell, value, ctx) {
  const W = p.width;
  const H = p.height;
  const g = grid.slice();
  g[cell] = value;
  const dr = new Uint8Array(H);
  const dc = new Uint8Array(W);
  dr[(cell / W) | 0] = 1;
  dc[cell % W] = 1;
  const st = propagate(p, g, ctx, dr, dc);
  return { status: st, grid: g };
}

// Probing: every unknown cell is tried both ways. A value that contradicts
// is ruled out (the other trial's whole propagated grid is kept); the cells
// both trials agree on are forced. Repeats until a full pass moves nothing.
// The grid is already propagated to a fixed point by the caller.
// probe(p, grid, ctx, workAllowance): as above; with a work allowance it
// stops after that much work (the grid keeps whatever it forced so far).
function probe(p, grid, ctx, workAllowance) {
  const W = p.width;
  const H = p.height;
  const startWork = ctx.work;
  for (let moved = true; moved;) {
    moved = false;
    let anyUnknown = false;
    for (let i = 0; i < grid.length; i++) if (grid[i] === UNKNOWN) { anyUnknown = true; break; }
    if (!anyUnknown) return verifyGrid(p, grid) ? 'solved' : 'contradiction';
    for (let cell = 0; cell < grid.length; cell++) {
      if (grid[cell] !== UNKNOWN) continue;
      if (workAllowance !== undefined && ctx.work - startWork > workAllowance) return 'stuck';
      if (ctx.work >= ctx.budget) return 'stuck';
      const a = trialCell(p, grid, cell, FILLED, ctx);
      if (a.status === 'solved') { grid.set(a.grid); return 'solved'; }
      const b = trialCell(p, grid, cell, EMPTY, ctx);
      if (b.status === 'solved' && a.status === 'contradiction') { grid.set(b.grid); return 'solved'; }
      if (a.status === 'contradiction' && b.status === 'contradiction') return 'contradiction';
      if (a.status === 'contradiction') { grid.set(b.grid); moved = true; }
      else if (b.status === 'contradiction') { grid.set(a.grid); moved = true; }
      else if (a.status === 'stuck' && b.status === 'stuck') {
        const dr = new Uint8Array(H);
        const dc = new Uint8Array(W);
        let changed = false;
        for (let i = 0; i < grid.length; i++) {
          if (grid[i] === UNKNOWN && a.grid[i] !== UNKNOWN && a.grid[i] === b.grid[i]) {
            grid[i] = a.grid[i];
            changed = true;
            dr[(i / W) | 0] = 1;
            dc[i % W] = 1;
          }
        }
        if (changed) {
          const r = propagate(p, grid, ctx, dr, dc);
          if (r === 'solved') return 'solved';
          if (r !== 'stuck') return r;
          moved = true;
        }
      }
      if (ctx.work >= ctx.budget) return 'stuck';
    }
  }
  return 'stuck';
}

function solvePuzzle(p, workCap) {
  const W = p.width;
  const H = p.height;
  const lim = budgetFor(p);
  const ctx = { work: 0, budget: Math.min(lim.work, workCap), nodes: 0, nodeLimit: lim.nodes, noProbe: false, probeDecided: false };
  const stats = { work: 0, nodes: 0, status: 'unknown' };
  const countUnknown = (g) => { let n = 0; for (let i = 0; i < g.length; i++) if (g[i] === UNKNOWN) n++; return n; };

  // Depth-first search: propagate, probe, then branch on one cell of the
  // line with the fewest unknown cells, filled first.
  const search = (grid, dirtyR, dirtyC) => {
    if (ctx.nodes >= ctx.nodeLimit || ctx.work >= ctx.budget) return null;
    ctx.nodes++;
    const st = propagate(p, grid, ctx, dirtyR, dirtyC);
    if (st === 'solved') return grid;
    if (st !== 'stuck') return null;
    if (!ctx.noProbe) {
      const unkBefore = countUnknown(grid);
      // On huge loose puzzles a full probe pass costs ~40k work and resolves
      // ~nothing. Decide once, at the first big node: give probing a 20k
      // work trial slice; if it resolves under 1% of the unknowns, probing
      // is switched off for the puzzle, else it runs in full from then on.
      const trial = !ctx.probeDecided && unkBefore > 1500;
      // Big loose nodes get a capped probe slice (12k); only small residuals
      // get a full probe pass, where it is cheap and decisive.
      const allowance = trial ? 20000 : (unkBefore > 1500 ? 12000 : undefined);
      const pr = probe(p, grid, ctx, allowance);
      if (pr === 'solved') return grid;
      if (pr !== 'stuck') return null;
      if (trial) {
        ctx.probeDecided = true;
        const unkAfter = countUnknown(grid);
        if (unkBefore - unkAfter < unkBefore * 0.01) ctx.noProbe = true;
      }
    }
    let best = -1;
    let bestN = Infinity;
    for (let y = 0; y < H; y++) {
      let n = 0;
      let first = -1;
      for (let x = 0; x < W; x++) if (grid[y * W + x] === UNKNOWN) { n++; if (first < 0) first = y * W + x; }
      if (n > 0 && n < bestN) { bestN = n; best = first; }
    }
    for (let x = 0; x < W; x++) {
      let n = 0;
      let first = -1;
      for (let y = 0; y < H; y++) if (grid[y * W + x] === UNKNOWN) { n++; if (first < 0) first = y * W + x; }
      if (n > 0 && n < bestN) { bestN = n; best = first; }
    }
    const cell = best;
    const cy = (cell / W) | 0;
    const cx = cell % W;
    for (const v of [FILLED, EMPTY]) {
      const g = grid.slice();
      g[cell] = v;
      const dr = new Uint8Array(H);
      const dc = new Uint8Array(W);
      dr[cy] = 1;
      dc[cx] = 1;
      const r = search(g, dr, dc);
      if (r) return r;
      if (ctx.nodes >= ctx.nodeLimit || ctx.work >= ctx.budget) return null;
    }
    return null;
  };

  const start = new Int8Array(W * H);
  const solved = search(start, null, null);
  stats.work = ctx.work;
  stats.nodes = ctx.nodes;
  stats.status = solved ? 'solved' : (ctx.nodes >= ctx.nodeLimit || ctx.work >= ctx.budget ? 'budget' : 'exhausted');
  return { grid: solved, stats };
}

// -------------------------------------------------------------------- main
const I = process.env.MAKEFUN_INPUT_DIR ?? '/input';
const O = process.env.MAKEFUN_OUTPUT_DIR ?? '/output';
let globalRemaining = 600000; // whole-set work budget, counted in line solves
for (const id of readdirSync(I).sort()) {
  const p = parsePuzzle(readFileSync(join(I, id, 'puzzle.txt'), 'utf8'));
  const cap = Math.min(budgetFor(p).work, Math.max(5000, globalRemaining));
  const { grid, stats } = solvePuzzle(p, cap);
  globalRemaining -= stats.work;
  if (process.env.MAKEFUN_DEBUG) console.error(id, p.width + 'x' + p.height, stats.status, 'work=' + stats.work, 'nodes=' + stats.nodes);
  const lines = [];
  for (let y = 0; y < p.height; y++) {
    let row = '';
    for (let x = 0; x < p.width; x++) row += grid && grid[y * p.width + x] === FILLED ? '#' : '.';
    lines.push(row);
  }
  mkdirSync(join(O, id), { recursive: true });
  writeFileSync(join(O, id, 'solution.txt'), lines.join('\n') + '\n');
}
