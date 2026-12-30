module

public import HarmonicMap.SixSphere.SelfWHTenStar
public import HarmonicMap.SixSphere.SelfWHTenCoordinates
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum.OfScientific
import Mathlib.Tactic.Positivity

/-!
# The off-diagonal weak moment coefficient

III.4F.3 of `main.tex`. Recover the two weights only after
estimating the cleared linear form in the unshifted coordinates.
-/

public section

namespace HarmonicMap

private theorem ten_mixed_clear (s d e C A B : ℝ) (hd : 0 < d) (he : 0 < e) :
    d * e * (C + (s / d + s / e) * A + (5 * s / 72 + s / 18) * B) =
      d * e * C + s * (d + e) * A + d * e * (s / 8) * B := by
  have h : d * e * (s / d + s / e) = s * (d + e) := by
    rw [mul_add, mul_assoc d e (s / e), mul_div_cancel₀ _ he.ne',
      mul_comm d e, mul_assoc e d (s / d), mul_div_cancel₀ _ hd.ne']
    ring
  rw [mul_add, mul_add, ← mul_assoc _ _ A, h]
  ring

/-- The square of the mixed linear coefficient in (WH10). -/
theorem self_wh_ten_mixed (b Y x : ℝ) (hx : 0 ≤ x) (hx' : x ≤ 1) :
    let s := 1 - x
    let u := s / (6 * (10 * s + 2))
    let v := s / (6 * (6 * s + 1))
    let k := selfWRFourC b Y x +
      (u + v) * selfAWU 0 x * selfAWC 0 b Y x +
      (5 * s / 72 + s / 18) * selfAWU 6 x * selfAWC 6 b Y x
    k ^ 2 ≤ (46 - 16 * x) ^ 2 * selfWRSixR b Y := by
  intro s u v k
  let d := 6 * (10 * s + 2)
  let e := 6 * (6 * s + 1)
  let L := fun b Y => (d * e) * selfWRFourC b Y x +
    s * (d + e) * selfAWU 0 x * selfAWC 0 b Y x +
    (d * e) * (s / 8) * selfAWU 6 x * selfAWC 6 b Y x
  have hs : 0 ≤ s := sub_nonneg.mpr hx'
  have hd : 0 < d := by unfold d; positivity
  have he : 0 < e := by unfold e; positivity
  have hr : 0 ≤ selfWRSixR b Y := by unfold selfWRSixR; positivity
  have hk : d * e * k = L b Y := by
    have h := ten_mixed_clear s d e (selfWRFourC b Y x)
      (selfAWU 0 x * selfAWC 0 b Y x) (selfAWU 6 x * selfAWC 6 b Y x) hd he
    simp only [← mul_assoc] at h
    exact h
  have hl : L b Y = L 1 2 * b + L 0 10 * (Y / 10 - 0.2 * b) := by
    obtain ⟨h₁, h₂⟩ := self_wh_ten_coordinates b Y x
    unfold L
    rw [h₂, h₁ 0, h₁ 6]
    ring
  apply le_of_mul_le_mul_left _ (show 0 < (d * e) ^ 2 by positivity)
  rw [← mul_pow, hk, hl, ← mul_assoc ((d * e) ^ 2)]
  exact (self_wh_ten_dual b Y (L 1 2) (L 0 10)).trans
    (mul_le_mul_of_nonneg_right (self_wh_ten_star x hx hx') hr)

end HarmonicMap
