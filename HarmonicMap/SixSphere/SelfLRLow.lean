module

public import HarmonicMap.SixSphere.SelfLRSquare
import Mathlib.Tactic.Abel
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-!
# The signed low coefficients of the minimizing quadratic

III.6B.3 of `main.tex`. Complete the second coordinate
first. The positive Schur complement then multiplies the
square in the constant coordinate. This gives both signs
of the minimizer in III.7B.4.
-/

open MeasureTheory Metric Set
open scoped RealInnerProductSpace

public section

namespace HarmonicMap

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

private theorem lr_expand {Z : ℝ} (hz : 0 < Z) (A P : ℝ) (u v x y : E) :
    A * ‖x‖ ^ 2 + 2 * P * ⟪x, y⟫ + Z * ‖y‖ ^ 2 + (⟪u, x⟫ + ⟪v, y⟫) =
      (A - P ^ 2 / Z) * ‖x‖ ^ 2 + ⟪u - (P / Z) • v, x⟫ +
        (Z * ‖y + (P / Z) • x‖ ^ 2 + ⟪v, y + (P / Z) • x⟫) := by
  rw [norm_add_sq_real, real_inner_smul_right, real_inner_comm y x, norm_smul,
    Real.norm_eq_abs, mul_pow, sq_abs, inner_sub_left, real_inner_smul_left,
    inner_add_right, real_inner_smul_right]
  field_simp
  ring

private theorem lr_split {Z : ℝ} (hz : 0 < Z) (A P : ℝ) (x y : E) :
    A * ‖x‖ ^ 2 + 2 * P * ⟪x, y⟫ + Z * ‖y‖ ^ 2 =
      (A - P ^ 2 / Z) * ‖x‖ ^ 2 + Z * ‖y + (P / Z) • x‖ ^ 2 := by
  simpa only [smul_zero, sub_zero, inner_zero_left, add_zero] using
    lr_expand hz A P 0 0 x y

/-- The exact low inverse cost and the shift of the two signed low coordinates. -/
theorem self_lr_low {A P Z : ℝ} (hz : 0 < Z) (ha : 0 < A - P ^ 2 / Z) (u v x y : E) :
    let m := selfLRZero A P Z u v
    let n := selfLRTwo A P Z u v
    A * ‖x‖ ^ 2 + 2 * P * ⟪x, y⟫ + Z * ‖y‖ ^ 2 +
      (⟪u, x⟫ + ⟪v, y⟫) + selfLRLow A P Z u v / 4 =
        A * ‖x - m‖ ^ 2 + 2 * P * ⟪x - m, y - n⟫ + Z * ‖y - n‖ ^ 2 := by
  intro m n
  have h : y - n + (P / Z) • (x - m) = y + (P / Z) • x - selfLRFour Z v := by
    change y - (selfLRFour Z v - (P / Z) • m) + _ = _
    rw [smul_sub]
    abel
  have hm : m = selfLRFour (A - P ^ 2 / Z) (u - (P / Z) • v) := rfl
  rw [lr_expand hz, lr_split hz A P (x - m), h, hm, ← self_lr_square hz,
    ← self_lr_square ha, selfLRLow]
  ring

end HarmonicMap
