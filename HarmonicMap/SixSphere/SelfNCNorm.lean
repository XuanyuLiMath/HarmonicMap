module

public import HarmonicMap.Defs.SelfNC
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Abel

/-!
# Two signed directions in the inverse cost

III.7B.3 of `main.tex`. Use the norm bound after combining the
coordinates. Opposite signs then keep a multiple of X V + Y.
-/

open MeasureTheory Metric Set Matrix
open scoped ContDiff RealInnerProductSpace Matrix.Norms.Frobenius

public section

namespace HarmonicMap

local notation "𝔼" => EuclideanSpace ℝ (Fin 7)
local notation "𝔽" => EuclideanSpace ℝ (Fin 6)
local notation "𝕊" => sphere (0 : 𝔼) 1
local notation "𝕋" => sphere (0 : 𝔽) 1
local notation "μ" => sphereMeasure 𝔼
local notation "σ" => sphereMeasure 𝔽
local notation "𝓛" => Lp ℝ 2 σ
local notation "𝓑" => (Fin 6 → 𝓛)
local notation "𝓢" => (𝓛 × 𝓛 × 𝓑)
local notation "𝕄" => Matrix (Fin 6) (Fin 6) ℝ

/-- Separate envelopes on the signed coefficients of a two-vector expression. -/
theorem self_nc_norm (b v : 𝔽) {a c A C : ℝ} (ha : |a| ≤ A) (hc : |c| ≤ C) :
    ‖a • b + c • v‖ ≤ A * ‖b‖ + C * ‖v‖ := by
  refine (norm_add_le _ _).trans ?_
  rw [norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs]
  exact add_le_add (mul_le_mul_of_nonneg_right ha (norm_nonneg _))
    (mul_le_mul_of_nonneg_right hc (norm_nonneg _))

/-- The signed improvement in the constant row of the raising term. -/
theorem self_nc_signed (b v : 𝔽) {a c : ℝ}
    (ha : a ∈ Icc 196 214) (hc : c ∈ Icc 216.7 221) :
    ‖(-a) • b + c • v‖ ^ 2 ≤
      (214 * ‖b‖ + 221 * ‖v‖) ^ 2 - 2 * 196 * 216.7 * (‖b‖ * ‖v‖ + ⟪b, v⟫) := by
  have hp : 0 ≤ ‖b‖ * ‖v‖ + ⟪b, v⟫ := by
    linarith only [(abs_le.mp (abs_real_inner_le_norm b v)).1]
  have h₀ : 0 ≤ a := le_trans (by norm_num) ha.1
  have h₁ : 0 ≤ c := le_trans (by norm_num) hc.1
  have h := pow_le_pow_left₀ (by positivity)
    (add_le_add (mul_le_mul_of_nonneg_right ha.2 (norm_nonneg b))
      (mul_le_mul_of_nonneg_right hc.2 (norm_nonneg v))) 2
  have h' := mul_le_mul_of_nonneg_right
    (mul_le_mul ha.1 hc.1 (by norm_num) h₀) hp
  rw [norm_add_sq_real, real_inner_smul_left, real_inner_smul_right,
    norm_smul, norm_smul, mul_pow, mul_pow, Real.norm_eq_abs, Real.norm_eq_abs,
    sq_abs, sq_abs, neg_sq]
  linarith only [h, h']

/-- Combine two coefficient triples at the exact signed Schur ratio. -/
theorem self_nc_combine (b v : 𝔽) (a c d f u : ℝ) :
    a • b + c • v - u • (d • b + f • v) =
      (a - u * d) • b + (c - u * f) • v := by
  rw [smul_add, smul_smul, smul_smul, sub_smul, sub_smul]
  abel

end HarmonicMap
