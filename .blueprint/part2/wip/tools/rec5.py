import os
C3=os.environ['C3']; C5=os.environ['C5']
PLANREP=[('''### II.3 — `Comparison.comparison_sum_nonpos` (lines 1338–1675)
''',f'''### II.3 — `Comparison.comparison_sum_nonpos` (lines 1338–1675)

**Proved** (commit `{C3}`, statement unchanged) from `degree_coupling`, `lengthVariance_le` and the statements of `third_harmonic_inequality`, `exterior_product_estimates`, `angular_energy` and `angular_inverse_estimates`, which are
still open: `Defs/{{ComparisonCore, PlainCore}}`, `Calculus/Bivector`, `Analysis/BandOperator`, `Sphere/{{VectorArrays, TensorStep}}`, `SixSphere/{{Test*, Core*, Even*, Exterior{{Density, Identities, Tail}}, TensorLink, ThetaIdentity,
FrameBounds, NormalizedFrame, AngularFrame, MeanCoupling, ComparisonCore, Comparison}}`; 9,200 lines (about 4,000 of them belong to II.B.3 and II.B.2). `core_comparison` is the inequality for every test, used again in II.5 and II.D.
'''),
('''### II.5 — `StressTest.spreadBounds_of_reducedBounds` (lines 1919–2288)
''',f'''### II.5 — `StressTest.spreadBounds_of_reducedBounds` (lines 1919–2288)

**Proved** (commit `{C5}`, statement unchanged) from the core inequality of II.3 and the statements of the appendix lemmas that are still open: `Defs/StressCore`, `SixSphere/{{StressFrame, OddGap, StressColumn, CoreUses, StressScalar,
StressRows, StressMean, StressDiagonal, AxisEnergy, LinkScalars, StressGain, CoreEven, StressEven, StressCore, StressTest}}`; 3,500 lines.
''')]
FILL=f'''**II.3, `comparison_sum_nonpos`** (commit `{C3}`). The statement is unchanged; `hk` is not used by the proof (linter switched off for this theorem). Departures from main.tex: (a) the inequality is proved once, for
tests with a diagonal correction, before the signs of (E.B1) and of the trace are used (`core_comparison`); II.3, II.5 and II.D are three specializations, so the collection of terms in II.5.2 and II.D is not repeated;
(b) the collection is done on real numbers (`core_collect`, `core_final`), with one variable for each quantity of the link; (c) the term `.40 d G` of `Q_j` comes from II.C.2 (`21 · .018 = .378`), an edge that was missing in
PART2_PLAN.md; (d) the slopes `∫ ξ_i (V_Z · (u - ū))` of the correction are bounded through `7 ∫ ⟨T, y⟩² ≤ ∫ |y|²`. It uses the statements of II.B.2–II.B.5. The identities (E.D), the bound for the projections of degree one
(the last item of II.B.3) and the bound `U'_j ≤ X n_j` were proved on the way and are installed with it.

**II.5, `spreadBounds_of_reducedBounds`** (commit `{C5}`). The statement is unchanged. Departures from main.tex: (a) in II.5.1 there are no projections onto degrees `≥ 3` and no positive part: one more term, `10 ∫ (odd part
of χ y)²`, in the energy gap makes the omitted column a pointwise quadratic form in the even and the odd part of the height; `λ = 1.1` is the value of II.2; (b) the reciprocal is replaced by its tangent at `u₀ = 0`, so
`ρ₀ = 1 + δ_z z` and `ρ₁ = z / 18`; (c) `κ = 36 β`, `σ = 5`, `V_c = 1.12 d` in both rows, so the projection cost is exactly zero and the rows differ only in `β = .28, .39`; (d) (E.AX) is used with `1 - s - B` in place of
`n_2`. The tables at lines 2149–2153 and 2207–2211 are replaced by two polynomial inequalities in four real variables.'''
POINTER='''Branch `n7-high`. Goal: all of Part II (`pr:high`), chapter by chapter, without stopping. Finished with the axioms `propext`, `Classical.choice`, `Quot.sound` only: II.A.1, II.A.2, II.A.3,
II.B.1, II.C.2, II.1, II.2, II.7, the converse `radial_isometry_satisfies_hypotheses` and the glue `main_n7_high`. II.3, II.4 and II.5 are proved from the statements of II.B.2–II.B.5 and II.C.1. 7 `sorry`s remain, all chapter
lemmas in `HarmonicMap/SixSphere/`: II.B.2–II.B.5, II.C.1, II.6, II.D. The proof of II.D is complete in `.blueprint/part2/wip/` (`LastTests`) up to `oddReserve_gain` (piece J of the plan of II.D) and `third_harmonic_core` of
II.B.2. The detailed plans are in `.blueprint/part2/`; finished modules that are not yet installed are in `.blueprint/part2/wip/` (module prefix `P2`, to be replaced by the final path given in the plan; delete the folder when
everything is installed).'''
