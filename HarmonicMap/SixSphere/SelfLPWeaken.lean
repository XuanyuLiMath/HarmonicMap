module

public import HarmonicMap.Defs.SelfLO
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-!
# Absorbing the mixed rounding error

III.7B.1 of `main.tex`, (FI1). The two diagonal margins pay for the
error in the mixed entry by the arithmetic-geometric mean inequality.
-/

open scoped RealInnerProductSpace

public section

namespace HarmonicMap

/-- Lowering the entries with the margins of (FI1) decreases the whole form. -/
theorem self_lp_weaken {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {A P Z D A' P' Z' D' R : ℝ}
    (ha : A' + 0.015 ≤ A) (hp : |P - P'| ≤ 0.015) (hz : Z' + 0.015 ≤ Z)
    (hd : D' ≤ D) (x y : E) (hr : 0 ≤ R) :
    selfLOForm A' P' Z' D' x y R ≤ selfLOForm A P Z D x y R := by
  have hm : -((P - P') * ⟪x, y⟫) ≤ 0.015 * (‖x‖ * ‖y‖) := by
    refine (neg_le_abs _).trans ?_
    rw [abs_mul]
    exact mul_le_mul hp (abs_real_inner_le_norm x y) (abs_nonneg _) (by norm_num)
  unfold selfLOForm
  linarith only [hm, sq_nonneg (‖x‖ - ‖y‖), mul_le_mul_of_nonneg_right ha (sq_nonneg ‖x‖),
    mul_le_mul_of_nonneg_right hz (sq_nonneg ‖y‖), mul_le_mul_of_nonneg_right hd hr]

end HarmonicMap
