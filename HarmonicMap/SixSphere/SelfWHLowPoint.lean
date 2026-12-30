module

public import HarmonicMap.SixSphere.SelfWHTen
public import HarmonicMap.SixSphere.SelfWHLowSplit
import Mathlib.Tactic.Linarith

/-!
# Pairing the low strong degrees at opposite heights

III.4F.3 of `main.tex`. Apply (WH10) to the signed pair in
(4C.4) and leave both low sources in the form used in (WH6).
-/

open scoped RealInnerProductSpace

public section

namespace HarmonicMap

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

private theorem wh_low_cost {a m t c p q j h : ℝ} (ht : t = m + p + q)
    (hu : a - c - m ≤ j + h) : a - c - t + p + q ≤ j + h := by
  linarith only [ht, hu]

/-- The cost of the angular-zero and angular-two terms in (4C.4), with the
two shifted contributions displayed on the left for combination with (WH6). -/
theorem self_wh_low_point (b Y x l k r : ℝ) (hx : 0 ≤ x) (hx' : x ≤ 1)
    (hk : k ^ 2 = l * x) (hr : r ^ 2 = 1 - x) (D d Z z V v W : H) :
    let s := 1 - x
    let A := selfAWU 0 x
    let B := selfAWU 6 x
    let P := selfAWC 0 b Y x
    let Q := selfAWC 6 b Y x
    let C := selfWRFourC b Y x
    let N := selfWRSixD b Y x
    let R := selfWRSixR b Y
    let E := (2 : ℝ)⁻¹ • (V - v)
    let O := (2 : ℝ)⁻¹ • (V + v)
    let f := Real.sqrt 6 • ((2 : ℝ)⁻¹ • (D + d) - W)
    let g := Real.sqrt 6 • ((2 : ℝ)⁻¹ • (D - d))
    let U := (Real.sqrt 6 / Real.sqrt 5) • ((2 : ℝ)⁻¹ • (Z + z) + W)
    let T := (Real.sqrt 6 / Real.sqrt 5) • ((2 : ℝ)⁻¹ • (Z - z))
    let M := (P - k * A) * ⟪D, V⟫ + (Q - k * B) * ⟪Z, V⟫
    let M' := (P + k * A) * ⟪d, v⟫ + (Q + k * B) * ⟪z, v⟫
    let J := (10 * s + 2) * ‖f‖ ^ 2 + (6 * s + 1) * ‖g‖ ^ 2 +
      12 * ‖U‖ ^ 2 + 15 * ‖T‖ ^ 2
    N * (‖E‖ ^ 2 + ‖O‖ ^ 2) - 2 * k * C * ⟪E, O⟫ - r * (M + M') +
      2 * k * r * (B - A) * ⟪E, W⟫ + 2 * r * (P - Q) * ⟪O, W⟫ ≤
      J + (selfWHTenD false x R l * ‖E‖ ^ 2 + selfWHTenD true x R l * ‖O‖ ^ 2 +
        2 * selfWHTenK x R l * ‖E‖ * ‖O‖) := by
  intro s A B P Q C N R E O f g U T M M' J
  exact wh_low_cost (self_wh_low_split P Q A B k r D d Z z V v W)
    (self_wh_ten b Y x l k r hx hx' hk hr E O f g U T)

end HarmonicMap
