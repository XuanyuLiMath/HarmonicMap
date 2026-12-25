C='137b4a9'
PLANREP=[('''### II.B.5 — `AngularInverse.angular_inverse_estimates` (lines 3333–3445)
''',f'''### II.B.5 — `AngularInverse.angular_inverse_estimates` (lines 3333–3445)

**Proved** (commit `{C}`, statement unchanged, no open input): `Defs/QuadraticSplit`, `Sphere/{{QuadraticPart, AxisIntegrals, AxisIntegrability, AxisInequalities}}`, `SixSphere/{{AxisCrossMoment, WeightedOddMoment, AngularVariance,
InverseDefect, ProductMean, QuadraticLength, LengthPairing, WeightedMean, AngularInverse}}`; 4,900 lines (1,200 of them, `QuadraticSplit` and `QuadraticPart`, are shared with II.6).
'''),('''### II.B.3 — `ExteriorProducts.exterior_product_estimates` (lines 3127–3295)
''',f'''### II.B.3 — `ExteriorProducts.exterior_product_estimates` (lines 3127–3295)

**All items except (E.PE) are proved** and installed (commits `f188fc8`, `{C}`): (E.D) in `ExteriorIdentities`, (E.PE2), (E.CT), (E.ZD) and `D'_j ≤ (17/8) X n_j` in `ExteriorDegree`, (E.PD) in `ExteriorGap`.
''')]
FILL=f'''**II.B.5, `angular_inverse_estimates`** (commit `{C}`). The statement is unchanged; axioms `propext`, `Classical.choice`, `Quot.sound` only. Departures from main.tex: (a) (E.IA) is not used: the angular defect is an algebraic
expression in the `χ_i`, and the only analytic input is one Cauchy–Schwarz inequality for a pair of axes, `(Γ_i - Γ_j)² ≤ (ν_ij / 18)(x_i - x_j)(χ_j - χ_i)`, proved with `φ² + c` and `c → 0`; (b) integrability of `ξ_i² / φ²`
comes from a uniform bound for the regularized integrals and Fatou's lemma, not from Gaussian integrals; (c) in (E.EM2) the pairing of `φ` with the part of degree two is bounded by
`64 (∫ φ ⟨ξ, T ξ⟩)² ≤ ∫ |V T ξ|²`, from the first-moment integration by parts applied to `√(φ² + δ²) ⟨ξ, T e_i⟩`, instead of the differences `γ_i - γ_7`; the constant is `63/64` in place of `1`; (d) `‖Π_{{≥4}} φ‖` is not used:
`∫ φ h = -(1/2) ∫ ((φ - 1)² - m) h` for `h` orthogonal to all polynomials of degree at most two. The commit also contains the degree estimates of II.B.3 (all items of `exterior_product_estimates` except (E.PE)).'''
POINTER='''Branch `n7-high`. Goal: all of Part II (`pr:high`), chapter by chapter, without stopping. Finished with the axioms `propext`, `Classical.choice`, `Quot.sound` only: II.A.1, II.A.2, II.A.3,
II.B.1, II.B.5, II.C.2, II.1, II.2, II.7, the converse `radial_isometry_satisfies_hypotheses` and the glue `main_n7_high`. II.3, II.4 and II.5 are proved from the statements of II.B.2–II.B.4 and II.C.1. 6 `sorry`s remain, all
chapter lemmas in `HarmonicMap/SixSphere/`: II.B.2, II.B.3 (only (E.PE) is open; the assembly is `ExteriorProducts` in `.blueprint/part2/`, see its plan), II.B.4, II.C.1, II.6, II.D. The proof of II.D is complete in
`.blueprint/part2/wip/` (`LastTests`) up to `third_harmonic_core` and the coupling lemmas of II.B.2. The detailed plans are in `.blueprint/part2/`; finished modules that are not yet installed are in `.blueprint/part2/wip/`
(module prefix `P2`, to be replaced by the final path given in the plan; delete the folder when everything is installed).'''
