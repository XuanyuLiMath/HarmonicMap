PLAN={
'II.2 — ':'''- **Status (2026-12-23):** proved; standard axioms only. The statement is unchanged.
- **For later chapters:** `column_excess_ge` (the column formula (E.8)–(E.9) for any linear part, mean part and weight, also for `w₀ · b ≠ 0`),
  `reducedTrace_nonneg_of_omitted` (omitting `k - r` columns), `exists_basis_perp` (an orthonormal target basis with many vectors perpendicular to a
  subspace), `integral_gradNormSq_linear_mul_height` and `linear_mul_height_gap` (energy and spectral gap of `(χ₀ + ⟨ξ, a⟩) (u · b)`), `testField_eq_columnField`,
  `normSq_normalizedHarmonic_le`, `sum_normSq_normalizedHarmonic`.
- **Files:** `Defs/ColumnField`, `Link/ColumnForms`, `SixSphere/{ColumnFormula, OmittedColumns, LinearHeight, EightScalar, FirstColumn, EightColumns}`.
- **Size:** 1,767 lines (the first estimate was 700–900). **Risk: none left.**''',
'II.7 — ':'''- **Status (2026-12-23):** proved; standard axioms only. The statement is unchanged.
- **For II.D:** `correctionMass_le`, `correctionMass_le_div` (bounds for `T = ∑ x_i p_i²`), `spread_mul_pairRatio_ge` (`R ≥ 1 - 6 d`), `sq_sub_one_le_spread`.
- **Size:** 300 lines (the estimate was 200–300). **Risk: none left.**''',
'Headline items':'''- `main_n7_high`: glue proved (commit `ae89883`); it depends only on `link_classification_d6_high`.
- `radial_isometry_satisfies_hypotheses`: `isStableTangentMap_linearIsometryEquiv_normalize` is square only, but `integral_radialPart_nonneg`
  already allows any target. Split `Ψ = O X + N` with `N ⊥ range O`: the part `O X` reduces to the existing square case, and the normal
  part needs `h - d ≥ 0`, that is `25/4 - 6 = 1/4`. 200–350 lines. Independent of everything else.''',
}
FILL='''**II.7, `lastSums_exclusion`** (commit `7829dc0`, `SixSphere/Exclusion.lean`). The statement is unchanged. Departures from main.tex: (a) `T = ∑ x_i p_i²` is bounded with a
quadratic majorant of `y²/(1+y)` on `y ≥ -q` (equality for one entry `1 - q` and six entries `1 + q/6`), which is linear in `d`; the interval `.08 ≤ d < .1176` is cut at `.095`
and `.108`, and on each part a convex quadratic in `d` is checked at the two ends, instead of the concavity of the paper's bound in `d`; (b) for `d < .08` the simpler bound
`T ≤ 7τ²d/.307` is enough; (c) `R ≥ 1 - 6d` is proved pair by pair with Cauchy's inequality for the other five numbers. The hypothesis `x_i < 1.84` is not used (it is kept, with the
linter switched off for this theorem). Two helper agents for this lemma were stopped at the start by an automated safeguard (`[cyber]`, a false alarm on an inequality for seven
real numbers); the orchestrator proved it.

**II.2, `firstTest_trace_nonneg`** (commit `a699fe6`). The statement is unchanged. The column formula is proved for a general function `N ξ + w₀ - (χ₀ + ⟨ξ, a⟩) u` and an arbitrary weight `λ`
in the bound for the mixed derivative, so that II.5.1 and II.6 can use it. Departures from main.tex: (a) the omitted columns belong to a basis chosen perpendicular to the range of the first
harmonic and to the mean, so the linear functions of the paper that measure the difference are zero; (b) the energy of `χ y` is bounded with the degrees 0 and 1 only (eigenvalue 14 from degree
two on), with `‖Π₁(χ y)‖² ≤ (4/21)|a|² ∫ y²` from Cauchy's inequality and the fourth moments; (c) the final inequality is proved pointwise in `ξ` after the spectral bound, with
`(34.4 χ₀ + 16.8) M` for the linear terms (the paper has `34.33 χ₀ + 16.8`) and `χ₀ ≥ .99 + 5.6 M²`.'''
POINTER='''Branch `n7-high`. Goal: all of Part II (`pr:high`), chapter by chapter, without stopping. Finished with the axioms `propext`, `Classical.choice`, `Quot.sound` only: II.A.1, II.A.2, II.A.3,
II.1, II.2, II.7 and the glue `main_n7_high`. 13 `sorry`s remain: 12 chapter lemmas in `HarmonicMap/SixSphere/` (II.B.1–II.B.5, two in II.C, II.3, II.4, II.5, II.6, II.D) and
`radial_isometry_satisfies_hypotheses` in `HarmonicMap/Statement.lean`. In progress: the appendix estimates II.B.1–II.B.5 and the converse. PART2_PLAN.md has one entry per chapter;
the detailed plans that were used are recorded there when a chapter is finished.'''
