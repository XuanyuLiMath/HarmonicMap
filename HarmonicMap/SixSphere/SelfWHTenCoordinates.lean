module

public import HarmonicMap.Defs.SelfAW
public import HarmonicMap.Defs.SelfWRFour
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum.OfScientific
import Mathlib.Tactic.Convert
import Mathlib.Tactic.Positivity

/-!
# Linear forms in the two weak coordinates

III.4F.3 of `main.tex`. The coordinates are the unshifted mean
and the quadratic moment. The radial estimates instead use Y = 10v.
-/

public section

namespace HarmonicMap

/-- Expansion of both linear coefficients in the weak moment and mean. -/
theorem self_wh_ten_coordinates (b Y x : ℝ) :
    let m := Y / 10 - 0.2 * b
    (∀ i, selfAWC i b Y x = selfAWC i 1 2 x * b + selfAWC i 0 10 x * m) ∧
    selfWRFourC b Y x = selfWRFourC 1 2 x * b + selfWRFourC 0 10 x * m := by
  intro m
  constructor
  · intro i
    unfold m selfAWC selfWRSixA
    ring
  · unfold m selfWRFourC selfWRFourB selfWRFourMoment
    ring

/-- Weighted Cauchy in these coordinates, including the case of zero budget. -/
theorem self_wh_ten_dual (b Y c C : ℝ) :
    (c * b + C * (Y / 10 - 0.2 * b)) ^ 2 ≤
      (0.03857 * (c ^ 2 / 0.15 + C ^ 2 / 6.5)) * selfWRSixR b Y := by
  unfold selfWRSixR
  rw [← sub_nonneg]
  have h : 0 ≤ (6.5 * c * (Y / 10 - 0.2 * b) - 0.15 * C * b) ^ 2 / (0.15 * 6.5) :=
    by positivity
  convert h using 1
  ring

/-- The linear coefficient w needed again in III.4G.1. -/
theorem self_wh_ten_rho (b Y x : ℝ) (hx : 0 ≤ x) :
    let h := 0.69 * b - 3.5 * (Y / 10)
    let K := 0.45 * b + 1.5 * (Y / 10)
    (h + (x - 1 / 7) * K) ^ 2 ≤
      (0.086 - 0.11 * x + 0.159 * x ^ 2) * selfWRSixR b Y := by
  intro h K
  let p := (-0.01 : ℝ) + (x - 1 / 7) * 0.75
  let P := (-3.5 : ℝ) + (x - 1 / 7) * 1.5
  have he : h + (x - 1 / 7) * K = p * b + P * (Y / 10 - 0.2 * b) := by
    unfold h K p P
    ring
  rw [he]
  refine (self_wh_ten_dual b Y p P).trans (mul_le_mul_of_nonneg_right ?_ ?_)
  · unfold p P
    rw [← sub_nonneg]
    have h : 0 ≤ (159769 / 262500000 : ℝ) + 651 / 500000 * x +
        5259 / 5200000 * x ^ 2 := by positivity
    convert h using 1
    ring
  · unfold selfWRSixR
    positivity

end HarmonicMap
