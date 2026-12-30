module

public import Mathlib.Analysis.Real.Sqrt
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity

/-!
# Matrix bound for the two odd sources

III.4F.2, (WH8) of `main.tex` lines 15750–15797. Bound the coefficients
of the two squares and their mixed term separately. For the mixed term
the rational lower bound 0.81 for the product of square roots suffices.
-/

public section

namespace HarmonicMap

/-- The degree-three and tail estimates give the quadratic cost in (WH8). -/
theorem self_wh_eight_matrix (X V b v : ℝ) (hb : 0 ≤ b) (hv : 0 ≤ v) :
    ((29 * X + 142 * V) * b + (50 * X + 65 * V) * v) ^ 2 / 360 +
      ((51 * X + 33 * V) * b + (31 * X + 60 * V) * v) ^ 2 / 600 ≤
      (12 * X ^ 2 + 160 * V ^ 2) * (Real.sqrt 0.8 * b + Real.sqrt 0.83 * v) ^ 2 := by
  let M := 12 * X ^ 2 + 160 * V ^ 2
  have h₁ : (29 * X + 142 * V) ^ 2 / 360 + (51 * X + 33 * V) ^ 2 / 600 ≤ M * 0.8 := by
    unfold M
    linarith only [sq_nonneg X, sq_nonneg V, sq_nonneg (X - 4.9 * V)]
  have h₂ : (50 * X + 65 * V) ^ 2 / 360 + (31 * X + 60 * V) ^ 2 / 600 ≤ M * 0.83 := by
    unfold M
    linarith only [sq_nonneg X, sq_nonneg V, sq_nonneg (X - 9 * V)]
  have h₃ : (29 * X + 142 * V) * (50 * X + 65 * V) / 360 +
      (51 * X + 33 * V) * (31 * X + 60 * V) / 600 ≤ M * (Real.sqrt 0.8 * Real.sqrt 0.83) := by
    have hs : (0.81 : ℝ) ≤ Real.sqrt 0.8 * Real.sqrt 0.83 := by
      rw [← Real.sqrt_mul (by norm_num)]
      exact Real.le_sqrt_of_sq_le (by norm_num)
    refine le_trans ?_ (mul_le_mul_of_nonneg_left hs (show 0 ≤ M by unfold M; positivity))
    unfold M
    linarith only [sq_nonneg X, sq_nonneg V, sq_nonneg (X - 6 * V)]
  rw [add_sq (Real.sqrt 0.8 * b), mul_pow, mul_pow (Real.sqrt 0.83),
    Real.sq_sqrt (by norm_num), Real.sq_sqrt (by norm_num)]
  unfold M at h₁ h₂ h₃
  linarith only [mul_le_mul_of_nonneg_right h₁ (sq_nonneg b),
    mul_le_mul_of_nonneg_right h₂ (sq_nonneg v), mul_le_mul_of_nonneg_right h₃ (mul_nonneg hb hv)]

end HarmonicMap
