PLANREP=[('''### II.4 — `FirstReduction.reducedBounds_of_comparison` (lines 1677–1918)
''','''### II.4 — `FirstReduction.reducedBounds_of_comparison` (lines 1677–1918)

**Proved** (commit `c6a3e61`, statement unchanged) from `degree_coupling`, `lengthVariance_le` and the statements of `angular_inverse_estimates` and `inverseMomentConstant_table`, which are still open:
`Defs/{DirStep, Reduction}`, `Sphere/{DirStep, ParityParts, ProjectionParity}`, `Analysis/EvenAbsorption`, `SixSphere/{AngularLength, DegreeParity, DegreeSums, CoupledScalars, Reduction*, FirstReduction}`; 3,800 lines
(about 1,900 of them are shared with II.B.3, II.B.4 and II.3).
''')]
FILL='''**II.4, `reducedBounds_of_comparison`** (commit `c6a3e61`). The statement is unchanged; `hk` is not used by the proof (linter switched off for this theorem). Departures from main.tex: (a) the trivial
linear bound `D_f = 12.25 r = 85.75` is used, so (E.AX) and (E.A6) are not needed here; (b) all three rows use `u₀ = 1/10`, `κ = 24 β`, `D_-' = 5 β` and `β = 3/10, 3/10, 2/5`; the first two rows
differ only in the constant `C`, so there are two sets of estimates instead of three; (c) `V_φ = .018 d` in every row; (d) the even series is bounded by a telescoping sum of pairs, which is stated
in general (`tsum_absorb`) and used again in II.5 and II.D. It uses the statements of II.B.5 (the bounds for `a_*`) and II.C.1 (rows 1 to 3). Together with it the Parseval sums of the degree masses
(`degreeMass_sums`, `reducedScalar_relations`), the parity of the projections and the directional steps `Π_m(⟨ξ, a⟩ φ)` were installed; they are used by II.B.3, II.B.4 and II.3.'''
POINTER='''Branch `n7-high`. Goal: all of Part II (`pr:high`), chapter by chapter, without stopping. Finished with the axioms `propext`, `Classical.choice`, `Quot.sound` only: II.A.1, II.A.2, II.A.3,
II.B.1, II.C.2, II.1, II.2, II.7, the converse `radial_isometry_satisfies_hypotheses` and the glue `main_n7_high`; II.4 is proved from the statements of II.B.5 and II.C.1. 9 `sorry`s remain, all chapter
lemmas in `HarmonicMap/SixSphere/`: II.B.2–II.B.5, II.C.1, II.3, II.5, II.6, II.D. The proofs of II.3, II.5 and II.D are complete in `.blueprint/part2/wip/` up to the appendix chapters (`Comparison`,
`StressCore`, `LastTests`; the first also needs `transposeMass_le` of II.B.3, the last one `oddReserve_gain` and `third_harmonic_core` of II.B.2). The detailed plans are in `.blueprint/part2/`; finished
modules that are not yet installed are in `.blueprint/part2/wip/` (module prefix `P2`, to be replaced by the final path given in the plan; delete the folder when everything is installed).'''
