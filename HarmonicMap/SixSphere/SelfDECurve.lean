module

public import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum.OfScientific

/-!
# The scalar curve in (3A.1)

III.3A.1, `main.tex` lines 11863–11893. After clearing the positive
denominator, a square centered at 0.3297 with affine coefficient
leaves a nonnegative affine remainder.
-/

public section

namespace HarmonicMap

/-- The uniform curve bound used in the displacement estimate (DE). -/
theorem self_de_curve {z : ℝ} (hz : 0 ≤ z) (hz' : z ≤ 0.388) :
    let Q := 0.096084 + z * (2.67335 + 0.0141 * z - 2.72 / (1 - 0.2407 * z))
    z + 1.9 * Q ≤ 0.3393 := by
  dsimp only
  have hw : 0 < 1 - 0.2407 * z := by linarith only [hz']
  rw [mul_sub z, ← mul_div_assoc, mul_add (1.9 : ℝ), mul_sub (1.9 : ℝ),
    ← mul_div_assoc, ← add_sub_assoc, ← add_sub_assoc, sub_le_comm, le_div_iff₀ hw]
  linarith only [hz, sq_nonneg (z - 0.3297), mul_nonneg hz (sq_nonneg (z - 0.3297))]

end HarmonicMap
