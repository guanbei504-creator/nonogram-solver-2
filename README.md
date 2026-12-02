[![make.fun · nonogram-solver-01-run-20261202](https://make.fun/badge/nonogram-solver-01-run-20261202.svg)](https://make.fun/bounty/nonogram-solver-01-run-20261202?utm_source=github&utm_medium=readme&utm_campaign=nonogram-solver-01-run-20261202)
[![rank](https://make.fun/badge/nonogram-solver-01-run-20261202/guanbei504-creator/nonogram-solver/rank.svg)](https://make.fun/bounty/nonogram-solver-01-run-20261202/leaderboard?utm_source=github&utm_medium=readme&utm_campaign=nonogram-solver-01-run-20261202)
[![reward](https://make.fun/badge/nonogram-solver-01-run-20261202/guanbei504-creator/nonogram-solver/reward.svg)](https://make.fun/bounty/nonogram-solver-01-run-20261202?utm_source=github&utm_medium=readme&utm_campaign=nonogram-solver-01-run-20261202)

# Nonogram solver

A from-scratch nonogram solver for the make.fun competition
`nonogram-solver-01-run-20261202` (Node 22, single file `main.ts`).

## Method

- **Exact DP line solving**: for every row/column, forward/backward dynamic
  programming weighs all placements consistent with the known cells and
  forces the cells every placement agrees on; iterated to a fixed point.
- **Probing**: every unknown cell is tried both ways; a value that
  contradicts is ruled out, and cells both trials agree on are forced.
  Probing is switched off for a puzzle when a trial slice shows it resolves
  almost nothing (huge loose puzzles), where it would only burn budget.
- **Depth-first search**: branch on one cell of the line with the fewest
  unknown cells, filled first.
- All budgets are counted in work (line solves and search nodes), never in
  wall-clock time, so two executions write identical bytes.

## Local results (practice set, official `grade-local`, process driver)

- Score **600,000 / 1,000,000** (6 of 10 puzzles solved: i001–i006),
  all 10 instances answered in format (`passed: 1`).
- Each execution 5.3 s of the 60 s wall budget (9%).
- Entry size 15,570 bytes; L1 regrade reproduced byte for byte.

Freshly drawn sets of the same generator score 500,000–600,000
(5–6 of 10); the 60–70 tier resists exact search (the kit's own reference
search fails it at 2,000,000 work too) and is the next improvement target,
e.g. a deterministic local-search phase.
