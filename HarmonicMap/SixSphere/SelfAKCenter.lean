module

public import HarmonicMap.SixSphere.SelfAKFourth
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity

/-!
# The mixed coefficient of the radially even matrix

III.5A.3 of `main.tex`. The multiplier is proportional to the mean
matrix. Subtract its product's trace before applying the fourth moment
bound to the remaining Frobenius norm.
-/

open Matrix
open scoped Matrix.Norms.Frobenius

public section

namespace HarmonicMap

local notation "𝕄" => Matrix (Fin 6) (Fin 6) ℝ

/-- The trace-free product with the spread multiplier has norm at most 6.364 p times
the norm of the mean. -/
theorem self_ak_center_bound (v M : 𝕄) (hv : vᵀ = v) (hz : v.trace = 0)
    (hM : M = (Real.sqrt 24 / 4) • ((54 : ℝ) • v)) {p : ℝ} (hp : 0 ≤ p)
    (hk : 54 * ‖v‖ ≤ 7.114 * p) :
    ‖v * M - ((v * M).trace / 6) • (1 : 𝕄)‖ ≤ 6.364 * p * ‖v‖ := by
  have ht : (v * v).trace = ‖v‖ ^ 2 := by
    simpa only [hv] using self_ak_trace v
  have hs : 0.8 * (54 * ‖v‖) ^ 2 ≤ (6.364 * p) ^ 2 := by
    linarith only [pow_le_pow_left₀ (by positivity) hk 2, sq_nonneg p]
  apply le_of_sq_le_sq _ (by positivity)
  rw [self_ak_center, hM, smul_smul, Matrix.mul_smul, norm_smul, Real.norm_eq_abs,
    trace_smul, smul_eq_mul, ht]
  simp only [mul_pow, sq_abs, div_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 24)]
  linarith only [self_ak_fourth v hv hz, mul_le_mul_of_nonneg_right hs (sq_nonneg ‖v‖)]

/-- The centered matrix coefficient of the radial error in the mixed term of (AK2). -/
theorem self_ak_center_mixed (v M : 𝕄) (hv : vᵀ = v) (hz : v.trace = 0)
    (hM : M = (Real.sqrt 24 / 4) • ((54 : ℝ) • v)) {p h₀ : ℝ} (hp : 0 ≤ p)
    (hp' : p ≤ 1) (hk : 54 * ‖v‖ ≤ 7.114 * p) (hh : 0 ≤ h₀) (hh' : h₀ ≤ 0.021) :
    ‖(0.005 - 0.0025 * 54 * h₀) • v +
      (0.002 : ℝ) • (v * M - ((v * M).trace / 6) • (1 : 𝕄))‖ ≤
      (0.005 + 0.002 * 6.364 + 0.0025 * 54 * 0.021) * ‖v‖ := by
  have ha : |0.005 - 0.0025 * 54 * h₀| ≤ 0.005 + 0.0025 * 54 * 0.021 :=
    abs_le.mpr ⟨by linarith only [hh'], by linarith only [hh]⟩
  refine (norm_add_le _ _).trans ?_
  rw [norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs,
    abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 0.002)]
  linarith only [mul_le_mul_of_nonneg_right ha (norm_nonneg v),
    self_ak_center_bound v M hv hz hM hp hk, mul_le_mul_of_nonneg_right hp' (norm_nonneg v)]

end HarmonicMap
