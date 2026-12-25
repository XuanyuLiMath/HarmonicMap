module

public import HarmonicMap.Defs.SixSphereComparison

/-!
# The reduced test of chapter II.4

`main.tex` lines 1677–1917. The first reduction of chapter II.4 uses the comparison (E.12) with the
test (E.10) (`firstTest`) and the auxiliary constants `reductionParams`. `reductionTest` packages
these together with the scalars of a link into a `Comparison`.

`SixHarmonics.Coupled` collects the elementary relations between the scalars that hold for an
actual link with `s > 0` and `t > 0`: positivity and summability of the weighted harmonic masses,
the splitting bound for `v_*`, the energy-splitting bound for `w`, and the off-diagonal bounds
`N_le`, `N_two` of (E.PL) and (E.27).
-/

@[expose] public section

namespace HarmonicMap

/-- The elementary relations between the scalars of a link `S⁶ → S^k` with `s > 0`, `t > 0`
(`main.tex` lines 1346–1374, (E.PL) line 2948, (E.27) line 2995). -/
structure SixHarmonics.Coupled (D : SixHarmonics) : Prop where
  /-- `s = ‖Π₁ u‖² > 0`. -/
  s_pos : 0 < D.s
  /-- `t = E - 6 > 0`. -/
  t_pos : 0 < D.t
  /-- `B = |ū|² ≥ 0`. -/
  B_nonneg : 0 ≤ D.B
  /-- `X = x_1 ≥ 0`. -/
  X_nonneg : 0 ≤ D.x 0
  /-- `q_j = n_j / t ≥ 0`. -/
  q_nonneg : ∀ j, 0 ≤ D.q j
  /-- `∑ λ_j q_j` is summable. -/
  summable : Summable fun j => sphericalEigenvalue 6 j * D.q j
  /-- `v_* ≥ 0`. -/
  v_nonneg : 0 ≤ D.vStar
  /-- `v_* ≤ 1`. -/
  v_le : D.vStar ≤ 1
  /-- `w ≤ z / 8 + 1.75 z e_*`, from the energy splitting `8 (1 - s) ≤ t + 14 B`. -/
  w_le : D.w ≤ D.z / 8 + 1.75 * (D.z * D.eStar)
  /-- `|N_j| ≤ (X / 4) √(q_j q_{j+2})` for `j ≥ 2` ((E.PL), `main.tex` line 2948). -/
  N_le : ∀ j, 2 ≤ j → |D.N j| ≤ D.x 0 / 4 * √(D.q j * D.q (j + 2))
  /-- `N_2² ≤ q_2 q_4 (.098 d + .036 + (.146 + .056 (X - 2)) θ)` ((E.27), `main.tex` line 2995). -/
  N_two : D.N 2 ^ 2
    ≤ D.q 2 * D.q 4 * (0.098 * spread D.x + 0.036 + (0.146 + 0.056 * (D.x 0 - 2)) * D.θ)
  /-- `θ ≥ 0`. -/
  θ_nonneg : 0 ≤ D.θ

/-- The auxiliary constants of the reduced test of chapter II.4: the tangent point `u₀ = 1/10`, the
mean weight `κ = 24 β`, `D_-' = 5 β`, the trivial linear bound `D_f = 85.75 = 12.25 · 7`, and the
variance bound `V_φ = .018 d`. The paper (`main.tex` lines 1677–1917) takes other values; these
serve all three rows. -/
noncomputable def reductionParams (β σ C d : ℝ) : ComparisonParams where
  β := β
  u₀ := 1 / 10
  σ := σ
  κ := 24 * β
  C := C
  Dm' := 5 * β
  Df := 85.75
  Vφ := 0.018 * d

/-- The reduced test of chapter II.4: the test (E.10) with the constants `reductionParams` and the
scalars `D` of a link, as a `Comparison`. -/
noncomputable def reductionTest (β σ C : ℝ) (D : SixHarmonics) : Comparison :=
  ⟨firstTest, reductionParams β σ C (spread D.x), D⟩

/-- The factor of `q_2 q_4` in the bound (E.27) for `N_2²`:
`.098 d + .036 + (.146 + .056 (X - 2)) θ` (`main.tex` line 2995). -/
noncomputable def rowDefect (K : Comparison) : ℝ :=
  0.098 * spread K.D.x + 0.036 + (0.146 + 0.056 * (K.D.x 0 - 2)) * K.D.θ

end HarmonicMap
