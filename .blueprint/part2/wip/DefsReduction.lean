module

public import HarmonicMap.Defs.SixSphereComparison

/-!
# The elementary relations and the test of the reduced comparison (II.4)

`main.tex` lines 1677–1917. `SixHarmonics.Coupled` collects the elementary relations between the
scalars of a link `S⁶ → S^k` with `s > 0` and `t > 0` that the reduced comparison uses (nonnegativity
of the masses and pairings, the spectral summability, the bound `v_* ≤ 1`, and `(E.PL)`, `(E.27)`).
`reductionTest` is the comparison (E.12) specialised to the test (E.10) with the three rows of
constants of II.4.
-/

@[expose] public section

namespace HarmonicMap

/-- The elementary relations between the scalars of a link `S⁶ → S^k` with `s > 0`, `t > 0`
(`main.tex` lines 1680–1690). -/
structure SixHarmonics.Coupled (D : SixHarmonics) : Prop where
  /-- `s > 0`. -/
  s_pos : 0 < D.s
  /-- `t > 0`. -/
  t_pos : 0 < D.t
  /-- `B = |ū|² ≥ 0`. -/
  B_nonneg : 0 ≤ D.B
  /-- `X = x_1 ≥ 0`. -/
  X_nonneg : 0 ≤ D.x 0
  /-- `q_j ≥ 0`. -/
  q_nonneg : ∀ j, 0 ≤ D.q j
  /-- The Dirichlet series `∑ λ_j q_j` converges. -/
  summable : Summable fun j => sphericalEigenvalue 6 j * D.q j
  /-- `v_* ≥ 0`. -/
  v_nonneg : 0 ≤ D.vStar
  /-- `v_* ≤ 1`. -/
  v_le : D.vStar ≤ 1
  /-- `w ≤ z / 8 + 1.75 z e_*`, from the first-harmonic mass bound `8 (1 - s) ≤ t + 14 B`. -/
  w_le : D.w ≤ D.z / 8 + 1.75 * (D.z * D.eStar)
  /-- `(E.PL)`: `|N_j| ≤ (X / 4) √(q_j q_{j+2})` for `j ≥ 2`. -/
  N_le : ∀ j, 2 ≤ j → |D.N j| ≤ D.x 0 / 4 * √(D.q j * D.q (j + 2))
  /-- `(E.27)` at degree two. -/
  N_two : D.N 2 ^ 2 ≤ D.q 2 * D.q 4
    * (0.098 * spread D.x + 0.036 + (0.146 + 0.056 * (D.x 0 - 2)) * D.θ)
  /-- `θ ≥ 0`. -/
  θ_nonneg : 0 ≤ D.θ

/-- The auxiliary constants of the reduced comparison (`main.tex` lines 1691–1698): `u₀ = 1/10`,
`κ = 24 β`, `D_-' = 5 β`, `D_f = 85.75`, `V_φ = .018 d`; `β`, `σ`, `C` and the spread `d` are free. -/
noncomputable def reductionParams (β σ C d : ℝ) : ComparisonParams where
  β := β
  u₀ := 1 / 10
  σ := σ
  κ := 24 * β
  C := C
  Dm' := 5 * β
  Df := 85.75
  Vφ := 0.018 * d

/-- The comparison (E.12) for the test (E.10), the reduced constants, and the scalars `D` of a link
(`main.tex` lines 1685–1698). -/
noncomputable def reductionTest (β σ C : ℝ) (D : SixHarmonics) : Comparison :=
  ⟨firstTest, reductionParams β σ C (spread D.x), D⟩

end HarmonicMap
