// Nonogram solver entry: line solving (exact DP) + probing + DFS, budgeted by a deterministic work counter.
import { mkdirSync, readdirSync, readFileSync, writeFileSync } from 'node:fs';
import { join } from 'node:path';
import { parsePuzzle, solve, gridText } from './solver.mjs';

const I = process.env.MAKEFUN_INPUT_DIR ?? '/input';
const O = process.env.MAKEFUN_OUTPUT_DIR ?? '/output';
const TOTAL = 5e8, CAP_SMALL = 2e8; // ponytail: fixed work budget instead of a clock, so two runs are byte-identical

const jobs = readdirSync(I).sort().map((id) => ({ id, p: parsePuzzle(readFileSync(join(I, id, 'puzzle.txt'), 'utf8')) }));
// write a valid empty grid first, so every instance is answered even if something below throws
for (const { id, p } of jobs) { mkdirSync(join(O, id), { recursive: true }); writeFileSync(join(O, id, 'solution.txt'), gridText(p, new Int8Array(p.width * p.height))); }
jobs.sort((a, b) => a.p.width * a.p.height - b.p.width * b.p.height || (a.id < b.id ? -1 : 1));
let left = TOTAL;
jobs.forEach(({ id, p }, i) => {
  const n = p.width * p.height, share = left / (jobs.length - i);
  const budget = n <= 2600 ? Math.min(CAP_SMALL, left) : share;
  const r = solve(p, budget);
  left -= Math.min(r.work, budget);
  writeFileSync(join(O, id, 'solution.txt'), gridText(p, r.grid));
});
