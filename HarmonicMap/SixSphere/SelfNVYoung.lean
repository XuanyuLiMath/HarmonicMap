module

public import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity

/-!
# The two low skew costs in (FI22)

III.7D.2 of `main.tex`. Apply Cauchy with weights 1 and 14,
then split the first component by Young's inequality.
-/

public section

namespace HarmonicMap

/-- Bound the square of one skew source by the strong mass times a diagonal form. -/
theorem self_nv_young (a b c p X V : ℝ) (hp : 0 ≤ p) (hp' : p ≤ 1) :
    (a * p * X ^ 2 + b * X * V + c * p * V ^ 2) ^ 2 ≤
      ((20 * X ^ 2 + 280 * V ^ 2) / 20) *
        (2.25 * a ^ 2 * p ^ 2 * X ^ 2 + (1.8 * b ^ 2 + c ^ 2 / 14) * V ^ 2) := by
  have h : p ^ 2 ≤ 1 := by simpa using pow_le_pow_left₀ hp hp' 2
  calc
    _ ≤ ((20 * X ^ 2 + 280 * V ^ 2) / 20) *
        ((a * p * X + b * V) ^ 2 + (c * p * V) ^ 2 / 14) := by
      linarith only [sq_nonneg (14 * V * (a * p * X + b * V) - X * (c * p * V))]
    _ ≤ _ := by
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      linarith only [sq_nonneg (5 * a * p * X - 4 * b * V),
        mul_le_mul_of_nonneg_right h (sq_nonneg (c * V))]

/-- The two low skew projections give the first two summands of (FI22). -/
theorem self_nv_young_cost (p X V : ℝ) (hp : 0 ≤ p) (hp' : p ≤ 1) :
    let g := 20 * X ^ 2 + 280 * V ^ 2
    (3.20 * p * X ^ 2 + 48.1 * X * V + 8.34 * p * V ^ 2) ^ 2 / (4 * 25) +
      (0.84 * p * X ^ 2 + 13.4 * X * V + 1.85 * p * V ^ 2) ^ 2 / (4 * 66.5) ≤
        0.012 * p ^ 2 * g * X ^ 2 + 2.7 * g * V ^ 2 := by
  dsimp only
  have hg : 0 ≤ 20 * X ^ 2 + 280 * V ^ 2 := by positivity
  linarith only [self_nv_young 3.20 48.1 8.34 p X V hp hp',
    self_nv_young 0.84 13.4 1.85 p X V hp hp',
    mul_nonneg hg (sq_nonneg (p * X)), mul_nonneg hg (sq_nonneg V)]

end HarmonicMap
