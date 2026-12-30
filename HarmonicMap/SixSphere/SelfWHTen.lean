module

public import HarmonicMap.SixSphere.SelfWHTenCoefficients
public import HarmonicMap.SixSphere.SelfWHTenExpand
public import HarmonicMap.SixSphere.SelfWHTenSquares
import Mathlib.Tactic.Linarith

/-!
# The cost of the four remaining mixed terms

III.4F.3 of `main.tex`. Use the parity of each angular component
to pair it with its two sources. The diagonal and the signed mixed
coefficient are retained until after all four squares are completed.
-/

open scoped RealInnerProductSpace

public section

namespace HarmonicMap

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

private theorem ten_pair_upper (E O : H) {a c z L A B K : ℝ}
    (ha : a ≤ A) (hb : c ≤ B) (hk : |z * L| ≤ K) :
    a * ‖E‖ ^ 2 + c * ‖O‖ ^ 2 - 2 * z * L * ⟪E, O⟫ ≤
      A * ‖E‖ ^ 2 + B * ‖O‖ ^ 2 + 2 * K * ‖E‖ * ‖O‖ := by
  have hi : -(z * L * ⟪E, O⟫) ≤ K * (‖E‖ * ‖O‖) := by
    refine (neg_le_abs _).trans ?_
    rw [abs_mul]
    exact mul_le_mul hk (abs_real_inner_le_norm E O) (abs_nonneg _)
      ((abs_nonneg _).trans hk)
  linarith only [hi, mul_le_mul_of_nonneg_right ha (sq_nonneg ‖E‖),
    mul_le_mul_of_nonneg_right hb (sq_nonneg ‖O‖)]

private theorem ten_combine {a m p j k : ℝ} (h : a + p ≤ k) (h' : -p ≤ j + m) :
    a - m ≤ j + k := by linarith only [h, h']

/-- The pointwise form (WH10) for parity-separated angular data after including (WH9). -/
theorem self_wh_ten (b Y x l z r : ℝ) (hx : 0 ≤ x) (hx' : x ≤ 1)
    (hz : z ^ 2 = l * x) (hr : r ^ 2 = 1 - x) (E O f g U V : H) :
    let s := 1 - x
    let A := selfAWU 0 x
    let B := selfAWU 6 x
    let P := selfAWC 0 b Y x
    let Q := selfAWC 6 b Y x
    let C := selfWRFourC b Y x
    let D := selfWRSixD b Y x
    let R := selfWRSixR b Y
    let X := P • O - (z * A) • E
    let Z := P • E - (z * A) • O
    let W := Q • O - (z * B) • E
    let T := Q • E - (z * B) • O
    let J := (10 * s + 2) * ‖f‖ ^ 2 + (6 * s + 1) * ‖g‖ ^ 2 +
      12 * ‖U‖ ^ 2 + 15 * ‖V‖ ^ 2
    let M := 2 * r / Real.sqrt 6 * (⟪X, f⟫ + ⟪Z, g⟫ + Real.sqrt 5 * (⟪W, U⟫ + ⟪T, V⟫))
    D * (‖E‖ ^ 2 + ‖O‖ ^ 2) - 2 * z * C * ⟪E, O⟫ - M ≤
      J + (selfWHTenD false x R l * ‖E‖ ^ 2 + selfWHTenD true x R l * ‖O‖ ^ 2 +
        2 * selfWHTenK x R l * ‖E‖ * ‖O‖) := by
  intro s A B P Q C D R X Z W T J M
  let u := s / (6 * (10 * s + 2))
  let v := s / (6 * (6 * s + 1))
  let w := 5 * s / 72
  let t := s / 18
  obtain ⟨ha, hb, hk⟩ := self_wh_ten_coefficients b Y x l z hx hx' hz
  have he := self_wh_ten_expand u v w t A B P Q z C D E O
  exact ten_combine (he.trans_le (ten_pair_upper E O ha hb hk))
    (self_wh_ten_squares r s hr X Z W T f g U V)

end HarmonicMap
