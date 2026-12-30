module

public import Mathlib.Basic.Real.Basic
public import Mathlib.Tactic.NormNum.OfScientific
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# The trace polynomial in (FI7)

III.7C.1 of `main.tex`. Cancel the factor `1 + r` and express the
remainder using nonnegative powers of the two endpoint distances.
-/

public section

namespace HarmonicMap

/-- The fifth-degree trace polynomial bounds the radial term from below. -/
theorem self_mi_trace {r : ℝ} (hr : 0 ≤ r) (hr' : r ≤ 1) :
    let x := 1 - r ^ 2
    3.03 * x + 0.40 * x ^ 2 + 1.43 * x ^ 3 + 1.05 * x ^ 4 + 0.78 * x ^ 5 ≤
      x * (42.7562 / (1 + r) - 28.20 + 9.8865 * r) := by
  intro x
  have hc : x * (42.7562 / (1 + r)) = 42.7562 * (1 - r) := by
    rw [← mul_div_assoc, div_eq_iff (by positivity : 1 + r ≠ 0)]
    unfold x
    ring
  rw [mul_add x, mul_sub x, hc]
  let y := 1 - r
  have hy : 0 ≤ y := sub_nonneg.mpr hr'
  have h : 0 ≤ y * (397 + 295 * r + y ^ 2 * (65 + 400 * r) + 600 * y ^ 4 +
      y ^ 5 * (77600 + 139800 * r + 114300 * r ^ 2 + 46800 * r ^ 3 + 7800 * r ^ 4)) /
      10000 := by positivity
  apply sub_nonneg.mp
  refine h.trans (le_of_eq ?_)
  unfold x y
  ring

end HarmonicMap
