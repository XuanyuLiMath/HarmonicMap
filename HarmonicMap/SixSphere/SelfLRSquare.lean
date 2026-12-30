module

public import HarmonicMap.Defs.SelfLR
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Completing one Hilbert space square

III.6B.3 of `main.tex`. The radial mode of degree four is
shifted by the fixed source. The same identity gives the
cost of an arbitrary source on the remaining coordinates.
-/

open MeasureTheory Metric Set
open scoped RealInnerProductSpace

public section

namespace HarmonicMap

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- The exact completion at a positive weight. -/
theorem self_lr_square {D : ℝ} (hd : 0 < D) (u x : E) :
    D * ‖x‖ ^ 2 + ⟪u, x⟫ + (‖u‖ ^ 2 / D) / 4 =
      D * ‖x - selfLRFour D u‖ ^ 2 := by
  rw [selfLRFour, norm_sub_sq_real, real_inner_smul_right, real_inner_comm x u,
    norm_smul, Real.norm_eq_abs, mul_pow, sq_abs]
  field_simp
  ring

/-- The cost of a linear term, with the coefficient convention of (EV10). -/
theorem self_lr_young {D : ℝ} (hd : 0 < D) (u x : E) :
    -(‖u‖ ^ 2 / D) / 4 ≤ D * ‖x‖ ^ 2 + ⟪u, x⟫ := by
  have h := mul_nonneg hd.le (sq_nonneg ‖x - selfLRFour D u‖)
  rw [← self_lr_square hd] at h
  linarith only [h]

end HarmonicMap
