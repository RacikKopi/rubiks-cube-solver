# Rubik's Cube solver

A fast, deterministic Rubik's Cube solver in a single self-contained
TypeScript file (`main.ts`, Node 22, standard library only).

Entry for make.fun's **"Build the best Rubik's Cube solver, 29 November
2026"** bounty (rubiks-cube-solver-01-run-20261129, $175).

## What it does

Reads a set of 10 scrambled 3x3x3 cubes and writes a solving move
string for each, as short as it can find in the half-turn metric.

- Input: `MAKEFUN_INPUT_DIR` (default `/input`) holds one subdirectory
  per instance (`i001`..`i010`), each with `cube.txt`, a 54-letter
  facelet string in Kociemba order (faces U, R, F, D, L, B).
- Output: `MAKEFUN_OUTPUT_DIR/<id>/solution.txt` holds the moves,
  space-separated (e.g. `R U R' U'`), one line.
- One run answers the whole set in ~20 seconds on one CPU (limit 60 s)
  and is fully deterministic: two runs write the same bytes.

## Method

Herbert Kociemba's **two-phase algorithm** (1992):

- **Phase 1** drives (twist, flip, slice) to (0, 0, 0) -- the G1
  subgroup -- with all 18 moves, by IDA* over BFS pruning tables.
- **Phase 2** drives (corner perm, edge perm, slice perm) to solved
  with the 10 G1-preserving moves, again by IDA*.
- **Symmetry:** the cube is solved in all 24 orientations and the
  moves are conjugated back; the shortest verified solution wins.
  The G1 subgroup depends on which faces are U/D, so different
  orientations give genuinely different (often shorter) solutions.
- All tables are generated at run time from the cubie model (the
  repository stays far under the 1 MiB limit). The search is bounded
  by a node budget (2,000,000 per orientation), never by wall-clock
  time, so it is deterministic.

## Run it

```sh
mkdir -p out
MAKEFUN_INPUT_DIR=practice/input MAKEFUN_OUTPUT_DIR=out node main.ts
```

## Score

On the kit's practice set (10 cubes, 16-18 move scrambles, par =
scramble length - 2), this entry scores **645,325** (mean 645.3 points
per cube out of 1,000), against the house baseline's **564,967**
(make.fun's own two-phase 1.0.0, cubejs first solution of at most 22
moves). Verified with the kit's `grade-local` (deterministic: two runs
byte-identical). Average solution length 19.9 moves.

## Files

- `main.ts` -- the whole solver (cubie model, coordinates, tables,
  two-phase search, symmetry, I/O). No dependencies.
- `LICENSE` -- MIT.

## Notes

- The cubie move tables and the facelet layout are Kociemba's standard
  definitions, verified against the kit's `generator/subject/cube.mjs`.
  One correction worth noting: the D face's front row (D1 D2 D3)
  borders F and its back row (D7 D8 D9) borders B, so the DF edge's D
  facelet is D2 (index 28) and the DB edge's is D8 (index 34).
- The solver was built and verified in Python first (same algorithm,
  same tables), then ported to TypeScript; both produce identical
  solutions on the practice set.
