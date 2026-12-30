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

/-- The raising part at degree two couples to the lowering part at degree four. -/
theorem self_ht_contraction_two (A L : V) :
    ‖A‖ ^ 2 + ‖L‖ ^ 2 - ‖selfModeU 2 • A + selfModeV 4 • L‖ ^ 2 =
      ‖Real.sqrt 0.7 • A - Real.sqrt 0.3 • L‖ ^ 2 := by
  have hu : selfModeU 2 = Real.sqrt 0.3 := by unfold selfModeU; congr 1; norm_num
  have hv : selfModeV (2 + 2) = Real.sqrt 0.7 := by unfold selfModeV; congr 1; norm_num
  exact (self_ht_contraction 2 A L).trans (by rw [hu, hv])

end HarmonicMap
