# HarmonicMap

This repo is the Lean 4 formalization of the main theorem of

> X. Li, *[Classification of sphere-valued stable tangent maps in critical
> dimensions](https://www.alphaxiv.org/en/abs/2612.stable-sphere-valued-tangent-maps-classification)*.

## What is formalized

`HarmonicMap.th_main_smooth` (in `HarmonicMap/MainTheorem.lean`): the
classification of nonconstant stable harmonic maps `U : ℝⁿ∖{0} → Sᵏ` that are
smooth and homogeneous of degree zero, for `4 ≤ n ≤ 7` with `k = n − 1`, and
for `n = 7`, `k ≥ 7`, together with the converse.

**Not formalized:** the passage from `W^{1,2}_loc` stationary maps to maps
smooth off the origin (Proposition I.1, first half), which relies on the
regularity theorem of [LiRegularity]. All definitions used in the statement
are in `HarmonicMap/Defs/`.

## Verification

```
lake exe cache get
lake build HarmonicMap
```
Then check that the main theorem depends only on the standard axioms:
```lean
import HarmonicMap
#print axioms HarmonicMap.th_main_smooth
-- [propext, Classical.choice, Quot.sound]
```
There is no `sorry` and no `native_decide`. Lean `v4.36.0`, Mathlib commit `fc4f59e5…`.
A full build needs a lot of memory; use `LEAN_NUM_THREADS=2` if it runs out.

## Structure

- `HarmonicMap/Statement.lean`, `MainTheorem.lean`: the frozen statements
- `HarmonicMap/Defs/`: definitions
- `HarmonicMap/Sphere/`, `Link/`, `SixSphere/`, …: proofs, following Parts I–III of the paper
- `FILL.md`: chapter-by-chapter log, including places where the formal proof departs from the paper
- `BLUEPRINT.md`, `PART*_PLAN.md`: proof dependency trees

## Credits and AI use

Some files are adapted from
[differential-geometry](https://github.com/qinz1yang/differential-geometry) and TauCeti
(Apache-2.0); each such file names its source, commit and authors.

## License

Apache-2.0
