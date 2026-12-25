PLANREP=[('''### II.B.1 — `DegreeCoupling.degree_coupling` (lines 2883–2996)
''','''### II.B.1 — `DegreeCoupling.degree_coupling` (lines 2883–2996)

**Proved** (commit `bc70a52`, statement unchanged): `Defs/QuadraticOp`, `LinearAlgebra/SymmTraceFree`, `Analysis/QuadraticLadder`, `Sphere/QuadraticEnergy`, `SixSphere/DegreeCoupling`; 1,500 lines.
'''),('''### II.C — `LengthMoments.inverseMomentConstant_table`, `lengthVariance_le` (lines 3447–3726)
''','''### II.C — `LengthMoments.inverseMomentConstant_table`, `lengthVariance_le` (lines 3447–3726)

**II.C.2 proved** (commit `7610c12`, statement of `lengthVariance_le` unchanged, now in `SixSphere/LengthVariance.lean`): `Defs/LengthCertificate`, `Sphere/{Isometry, PowerForm, PowerFormMoments,
PowerFormComparison}`, `SixSphere/{LengthCertificateCore, LengthCert*, LengthCertificates, SpreadBounds, LengthVariance*}`; 1,850 lines. II.C.1 is in progress.
''')]
FILL='''**II.B.1, `degree_coupling`** (commit `bc70a52`). The statement is unchanged. Departures from main.tex: (a) the `1/4` bound for multiplication by `∑ c_i ξ_i²` from degree `j` to `j + 2` is
proved for every sphere of dimension `d ≥ 5` and arbitrary real weights, as `(max c - min c)/4`, with an energy identity (Dirichlet form of `q φ` for a quadratic form `q`), without Jacobi
polynomials; (b) no moments of order six or eight and no tensors: (E.27) follows from the ladder identities for the seven coordinates; (c) `θ ≥ 1 - 5 √(d/6)` is Cauchy's inequality for symmetric
trace-free matrices, with an explicit pair of matrices. `hu` (smoothness) is not used by the proof; it is kept, with the linter switched off for this theorem.

**II.C.2, `lengthVariance_le`** (commit `7610c12`). The statement is unchanged; the theorem moved from `LengthMoments.lean` to `LengthVariance.lean`, which the former imports. The route is new: no
Gamma function, no Laplace transform, no series. `(φ - r)⁴ - …` is bounded on `[0, √(max x)]` by a polynomial in `s = φ² - 1` plus a multiple of a comparison field with mean zero; the bound is a
polynomial certificate in `φ` with coefficients linear in `d`, checked in Bernstein form for four ranges (`r = 1` and `r = 17/20`, small and large `d`), and the radii in between follow by
convexity. The means of `s, s², s³` and of the comparison field come from one integration by parts on `S⁶`.'''
POINTER='''Branch `n7-high`. Goal: all of Part II (`pr:high`), chapter by chapter, without stopping. Finished with the axioms `propext`, `Classical.choice`, `Quot.sound` only: II.A.1, II.A.2, II.A.3,
II.B.1, II.C.2, II.1, II.2, II.7, the converse `radial_isometry_satisfies_hypotheses` and the glue `main_n7_high`. 10 `sorry`s remain, all chapter lemmas in `HarmonicMap/SixSphere/`: II.B.2–II.B.5,
II.C.1, II.3, II.4, II.5, II.6, II.D. The proofs of II.3, II.5 and II.D are complete in `.blueprint/part2/wip/` up to the appendix chapters (`Comparison`, `StressCore`, `LastTests`; the last one also
needs `oddReserve_gain`). The detailed plans are in `.blueprint/part2/`; finished modules that are not yet installed are in `.blueprint/part2/wip/` (module prefix `P2`, to be replaced by the
final path given in the plan; delete the folder when everything is installed).'''
