module

public import HarmonicMap.Defs.SelfMode
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# The complementary contraction square

III.5B.1 of `main.tex`, using (2C.1). The two contraction coefficients
form a unit vector, so the remaining mass is a single square.
-/

open scoped RealInnerProductSpace

public section

namespace HarmonicMap

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]

/-- The residual mass in a contracting pair is the square in the perpendicular direction. -/
theorem self_ht_contraction (i : ℕ) (A L : V) :
    let u := selfModeU i
    let v := selfModeV (i + 2)
    ‖A‖ ^ 2 + ‖L‖ ^ 2 - ‖u • A + v • L‖ ^ 2 = ‖v • A - u • L‖ ^ 2 := by
  have huv : selfModeU i ^ 2 + selfModeV (i + 2) ^ 2 = 1 := by
    unfold selfModeU selfModeV
    rw [Real.sq_sqrt (by positivity), Real.sq_sqrt (by positivity)]
    push_cast
    field_simp
    ring
  simp only [norm_add_sq_real, norm_sub_sq_real, norm_smul, mul_pow, Real.norm_eq_abs,
    sq_abs, real_inner_smul_left, real_inner_smul_right]
  linarith only [congrArg (fun t : ℝ => t * (‖A‖ ^ 2 + ‖L‖ ^ 2)) huv]

end HarmonicMap
