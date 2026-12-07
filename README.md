# rubiks-cube-solver-20261206-f3

A two-phase (Kociemba) Rubik's Cube solver for the make.fun bounty
[rubiks-cube-solver-01-run-20261206](https://make.fun/c/rubiks-cube-solver-01-run-20261206).

![competition](https://make.fun/badge/rubiks-cube-solver-01-run-20261206.svg)
![rank](https://make.fun/badge/rubiks-cube-solver-01-run-20261206/surebe/rubiks-cube-solver-20261206-f3/rank.svg)
![reward](https://make.fun/badge/rubiks-cube-solver-01-run-20261206/surebe/rubiks-cube-solver-20261206-f3/reward.svg)

`main.ts` reads every instance under `$MAKEFUN_INPUT_DIR/<id>/cube.txt`
and writes the shortest two-phase solution it can find under a fixed,
deterministic node budget (never the clock) to
`$MAKEFUN_OUTPUT_DIR/<id>/solution.txt`. Instead of stopping at the
first solution, it keeps improving: phase 1 is enumerated at every depth
against a live tightening bound, each G1 leaf completed by an exact
phase-2 search, over the cube's three axis views.

This F3 revision keeps the same algorithm and enumeration order as the
earlier entry and reworks the engine underneath it: allocation-free
table building, Int8 pruning tables from a single generic
pair-coordinate BFS, the corner permutation carried through phase 1 as
a coordinate, and later axis views seeded with the best length found so
far. The speed gained is reinvested as a larger node budget inside the
same wall-time envelope.

Verified locally before submission: practice set 701,567 (10/10
solved), 200-cube randomized harness 750,115 against the standing
entry's 745,652, byte-identical outputs across repeated runs.
