module

public import HarmonicMap.SixSphere.SelfWHTenMinorsFirst
public import HarmonicMap.SixSphere.SelfWHTenMinorsSecond
public import HarmonicMap.SixSphere.SelfWHTenForm
import Mathlib.Tactic.NormNum.OfScientific
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# The two diagonal estimates for the weak rotation

III.4F.3, (WH10) of `main.tex`, lines 15836–15898. Express both
squares in the moment and mean coordinates. The minor bounds for
Q1 and Q2 then give the two comparisons with the same budget.
-/

public section

namespace HarmonicMap

/-- The diagonal cost is bounded by the smaller of the two coefficients in (WH10). -/
theorem self_wh_ten_diagonal (b Y x : ℝ) (hx : 0 ≤ x) (hx' : x ≤ 1) :
    selfWRSixD b Y x ≤ min 4.25 (2.70 + 1.6 * x ^ 2) * selfWRSixR b Y := by
  let m := Y / 10 - 0.2 * b
  let v := 20 * x * (1 - x)
  let p := -0.01 + (x - 1 / 7) * 0.75
  let P := -3.5 + (x - 1 / 7) * 1.5
  have hd : selfWRSixD b Y x =
      31.25 * (p * b + P * m) ^ 2 + v * (0.75 * b + 1.5 * m) ^ 2 := by
    unfold selfWRSixD p P m v
    ring
  have hr : 0 ≤ selfWRSixR b Y := by
    unfold selfWRSixR
    positivity
  rw [hd, min_mul_of_nonneg _ _ hr]
  exact le_min
    (self_wh_ten_form 4.25 31.25 v p P 0.75 1.5 b m (self_wh_ten_minors_first x hx hx'))
    (self_wh_ten_form (2.70 + 1.6 * x ^ 2) 31.25 v p P 0.75 1.5 b m
      (self_wh_ten_minors_second x hx hx'))

end HarmonicMap
