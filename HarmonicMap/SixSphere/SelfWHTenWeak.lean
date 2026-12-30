module

public import HarmonicMap.SixSphere.SelfWHTenMinorsEven
public import HarmonicMap.SixSphere.SelfWHTenMinorsOdd
public import HarmonicMap.SixSphere.SelfWHTenForm
public import HarmonicMap.SixSphere.SelfWHTenCoordinates
import Mathlib.Tactic.Positivity

/-!
# The weak moment costs in the two parities

III.4F.3 of `main.tex`. Use the two remaining quadratic forms,
with the factor in each denominator cleared only once.
-/

public section

namespace HarmonicMap

private theorem ten_divide {d s t A B z R : ℝ} (hd : 0 < d)
    (h : s * A ^ 2 + d * t * B ^ 2 ≤ d * z * R) :
    s / d * A ^ 2 + t * B ^ 2 ≤ z * R := by
  apply le_of_mul_le_mul_left _ hd
  rw [mul_add, ← mul_assoc d (s / d), mul_div_cancel₀ _ hd.ne',
    ← mul_assoc d t, ← mul_assoc d z]
  exact h

/-- The two terms multiplying the budget R in addition to the common diagonal. -/
theorem self_wh_ten_weak (b Y x : ℝ) (hx : 0 ≤ x) (hx' : x ≤ 1) :
    let s := 1 - x
    let u := s / (6 * (10 * s + 2))
    let v := s / (6 * (6 * s + 1))
    let A := selfAWC 0 b Y x
    let B := selfAWC 6 b Y x
    v * A ^ 2 + (s / 18) * B ^ 2 ≤ (5.5 - 2 * x) * selfWRSixR b Y ∧
    u * A ^ 2 + (5 * s / 72) * B ^ 2 ≤ (5.65 - 1.7 * x) * selfWRSixR b Y := by
  intro s u v A B
  have hs : 0 ≤ s := sub_nonneg.mpr hx'
  let m := Y / 10 - 0.2 * b
  let p := selfAWC 0 1 2 x
  let P := selfAWC 0 0 10 x
  let q := selfAWC 6 1 2 x
  let Q := selfAWC 6 0 10 x
  have he := (self_wh_ten_coordinates b Y x).1
  unfold A B u v
  rw [he 0, he 6]
  constructor
  · let d := 6 * (6 * s + 1)
    apply ten_divide (show 0 < d by unfold d; positivity)
    exact self_wh_ten_form (d * (5.5 - 2 * x)) s (d * (s / 18)) p P q Q b m
      (self_wh_ten_minors_even x hx hx')
  · let d := 6 * (10 * s + 2)
    apply ten_divide (show 0 < d by unfold d; positivity)
    exact self_wh_ten_form (d * (5.65 - 1.7 * x)) s (d * (5 * s / 72)) p P q Q b m
      (self_wh_ten_minors_odd x hx hx')

end HarmonicMap
