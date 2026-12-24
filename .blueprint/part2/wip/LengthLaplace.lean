module

public import HarmonicMap.Defs.SixSphereMoments
public import Mathlib.MeasureTheory.Integral.IntegralEqImproper
public import Mathlib.Analysis.SpecialFunctions.Pow.Deriv

/-!
# II.C.1: Laplace representation — definitions

`main.tex` lines 3475–3531.  For seven numbers `x_i ≥ 0` with `∑ x_i = 7` and `d = spread x`, the
negative moments of `φ = (∑ x_i ξ_i²)^{1/2}` on `S⁶` are governed by the Laplace transforms of the
weighted Gaussian squares.  After the sphere integrals are rewritten as one–dimensional integrals in
the Laplace variable `t`, the reverse–Hölder constant of the ratio `χ_i/Γ_i²` is

`chiRatioBound m = (7168/1225) / ((m-2) · lapB m ²)`,  `lapB m = ∫₀^∞ t^{-1/2} (1+t)^{-m/2} dt`,

for any `m` with `2 < m ≤ k_i`.  This file fixes `lapB`, `chiRatioBound`, the shape parameter
`k_i`, and the factor `b(x)`, and records the elementary monotonicity of `chiRatioBound` in the
lower bound `lapB m ≥ B`.  The Beta integrals that evaluate `lapB` live in `LengthBeta`.
-/

open MeasureTheory Real

@[expose] public section

namespace HarmonicMap

/-- The one–dimensional integral `∫₀^∞ t^{-1/2} (1+t)^{-m/2} dt` (`main.tex` line 3496). -/
noncomputable def lapB (m : ℝ) : ℝ :=
  ∫ t in Set.Ioi (0 : ℝ), t ^ (-(1 : ℝ) / 2) * (1 + t) ^ (-m / 2)

/-- The reverse–Hölder constant `(7168/1225)/((m-2) · (lapB m)²)` controlling `χ_i/Γ_i²`
(`main.tex` lines 3493–3509). -/
noncomputable def chiRatioBound (m : ℝ) : ℝ :=
  7168 / 1225 / ((m - 2) * lapB m ^ 2)

/-- `k_i = (7 + 2 x_i)² / (7 (1 + d) + 2 x_i²)` with `d = spread x` (`main.tex` line 3473). -/
noncomputable def kVal (x : Fin 7 → ℝ) (i : Fin 7) : ℝ :=
  (7 + 2 * x i) ^ 2 / (7 * (1 + spread x) + 2 * (x i) ^ 2)

/-- `b(x) = 1 + 8 x (x - 1) / (49 + 50 x)` (`main.tex` line 3471). -/
noncomputable def bVal (x : ℝ) : ℝ := 1 + 8 * x * (x - 1) / (49 + 50 * x)

/-- If `B` is a positive lower bound for `lapB m` and `7168/1225 ≤ (m-2)·R·B²`, then
`chiRatioBound m ≤ R`. -/
theorem chiRatioBound_le {m B R : ℝ} (hm : 2 < m) (hB : 0 < B) (hlapB : B ≤ lapB m)
    (hR : 7168 / 1225 ≤ (m - 2) * R * B ^ 2) : chiRatioBound m ≤ R := by
  have hm2 : 0 < m - 2 := by linarith
  have hlapBpos : 0 < lapB m := lt_of_lt_of_le hB hlapB
  have hden : 0 < (m - 2) * lapB m ^ 2 := by positivity
  have hBsq : B ^ 2 ≤ lapB m ^ 2 := by nlinarith [hlapB, hB]
  have hRpos : 0 ≤ R := by nlinarith [hR, mul_pos hm2 (pow_pos hB 2)]
  rw [chiRatioBound, div_le_iff₀ hden]
  have h1 : (m - 2) * R * B ^ 2 ≤ (m - 2) * R * lapB m ^ 2 :=
    mul_le_mul_of_nonneg_left hBsq (by positivity)
  calc 7168 / 1225 ≤ (m - 2) * R * B ^ 2 := hR
    _ ≤ (m - 2) * R * lapB m ^ 2 := h1
    _ = R * ((m - 2) * lapB m ^ 2) := by ring

/-- `chiRatioBound m ≥ 0` for `2 ≤ m`. -/
theorem chiRatioBound_nonneg {m : ℝ} (hm : 2 ≤ m) : 0 ≤ chiRatioBound m := by
  rw [chiRatioBound]
  exact div_nonneg (by norm_num) (mul_nonneg (by linarith) (sq_nonneg _))

end HarmonicMap
