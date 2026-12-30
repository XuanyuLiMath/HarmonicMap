module

public import Mathlib.Analysis.InnerProductSpace.PiL2
import HarmonicMap.SixSphere.SelfOddPair
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Combining the two projected columns

III.6B.1 of `main.tex`, (EV1). Pair the column bounds with the input
weights 20 and 280, then complete the square against the high average.
-/

open scoped RealInnerProductSpace

public section

namespace HarmonicMap

local notation "𝔽" => EuclideanSpace ℝ (Fin 6)

/-- The two projected columns are controlled by the dual norm of the inputs. -/
theorem self_le_columns_sq (b v p q : 𝔽) {A B : ℝ} (ha : 0 ≤ A) (hb : 0 ≤ B)
    (hp : ‖p‖ ^ 2 ≤ A * ‖b‖ ^ 2) (hq : ‖q‖ ^ 2 ≤ B * ‖v‖ ^ 2) :
    ‖p + q‖ ^ 2 ≤ (20 * ‖b‖ ^ 2 + 280 * ‖v‖ ^ 2) * (A / 20 + B / 280) := by
  have h : 2 * (‖p‖ * ‖q‖) ≤ B / 14 * ‖b‖ ^ 2 + 14 * A * ‖v‖ ^ 2 := by
    apply self_odd_young (by positivity) (by positivity)
    rw [mul_pow]
    refine (mul_le_mul hp hq (sq_nonneg _) (by positivity)).trans_eq ?_
    ring
  refine (pow_le_pow_left₀ (norm_nonneg _) (norm_add_le p q) 2).trans ?_
  linarith only [hp, hq, h]

/-- Completing the square gives the factor of one fourth in (EV1). -/
theorem self_le_columns (b v p q y : 𝔽) {A B C : ℝ} (ha : 0 ≤ A) (hb : 0 ≤ B)
    (hc : 0 < C) (hp : ‖p‖ ^ 2 ≤ A * ‖b‖ ^ 2) (hq : ‖q‖ ^ 2 ≤ B * ‖v‖ ^ 2) :
    -(20 * ‖b‖ ^ 2 + 280 * ‖v‖ ^ 2) / (4 * C) * (A / 20 + B / 280) ≤
      C * ‖y‖ ^ 2 + ⟪p + q, y⟫ := by
  rw [div_mul_eq_mul_div, div_le_iff₀ (by positivity)]
  have h := mul_le_mul_of_nonneg_left (neg_le_of_abs_le (abs_real_inner_le_norm (p + q) y))
    (show 0 ≤ 4 * C by positivity)
  linarith only [self_le_columns_sq b v p q ha hb hp hq, h,
    sq_nonneg (‖p + q‖ - 2 * C * ‖y‖)]

end HarmonicMap
