module

public import HarmonicMap.SixSphere.SelfZonalBasic
public import HarmonicMap.Defs.SelfWHSharp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-!
# Low modes of the height projection

III.4A.4, `main.tex` lines 13912–13934. Complete the square on the
degree-four coefficient first, then on the mean. The strong and weak
components use different weights in (4A.3).
-/

public section

namespace HarmonicMap

/-- The two low-mode estimates in (4A.3), with `w = true` for the weak component. -/
theorem self_wh_low_with_charge (sharp : Bool) (m b F₂ F₄ c : ℝ) (h₂ : F₂ ^ 2 = 3 / 16 * b ^ 2)
    (hc : 4.97 ≤ c) (hc' : c ≤ 4.971) (w : Bool) :
    let d : ℝ := if w then 26.25 else 0
    let k := if w then selfWHCharge sharp m b else 17 * (m + b / 5) ^ 2
    (20 * c + d) * (m + b / 2) ^ 2 / 7 -
      (25 * c - d) * (selfZonalC 2 * F₂ + selfZonalC 3 * F₄) ^ 2 ≤
      7.5 * (m ^ 2 + F₂ ^ 2 + F₄ ^ 2) + 32 * F₄ ^ 2 + k := by
  let X := selfZonalC 2 * F₂
  let Y := selfZonalC 3 * F₄
  have hx : X ^ 2 = 7 / 176 * b ^ 2 := by
    unfold X
    rw [mul_pow, self_zonal_c_sq, h₂, ← mul_assoc]
    norm_num
  have hy : Y ^ 2 = 32 / 143 * F₄ ^ 2 := by
    unfold Y
    rw [mul_pow, self_zonal_c_sq]
    norm_num
  have hpos := mul_le_mul_of_nonneg_right hc' (sq_nonneg (m + b / 2))
  have hneg := mul_le_mul_of_nonneg_right hc (sq_nonneg (X + Y))
  cases w
  · have h₄ : 4.29 * b ^ 2 ≤ 7.5 * F₂ ^ 2 + 39.5 * F₄ ^ 2 + 124 * (X + Y) ^ 2 := by
      linarith only [hx, hy, h₂, sq_nonneg b,
        sq_nonneg (124 * X + (124 + 39.5 * 143 / 32) * Y)]
    have hm : 14.21 * (m + b / 2) ^ 2 ≤
        7.5 * m ^ 2 + 4.29 * b ^ 2 + 17 * (m + b / 5) ^ 2 := by
      linarith only [sq_nonneg (10.29 * m - 3.705 * b), sq_nonneg b]
    change (20 * c + 0) * (m + b / 2) ^ 2 / 7 - (25 * c - 0) * (X + Y) ^ 2 ≤
      7.5 * (m ^ 2 + F₂ ^ 2 + F₄ ^ 2) + 32 * F₄ ^ 2 + 17 * (m + b / 5) ^ 2
    linarith only [hm, h₄, hpos, hneg, sq_nonneg (m + b / 2), sq_nonneg (X + Y)]
  · have h₄ : 3.90 * b ^ 2 ≤ 7.5 * F₂ ^ 2 + 39.5 * F₄ ^ 2 + 98 * (X + Y) ^ 2 := by
      linarith only [hx, hy, h₂, sq_nonneg b,
        sq_nonneg (98 * X + (98 + 39.5 * 143 / 32) * Y)]
    have hm : 18 * (m + b / 2) ^ 2 ≤
        7.5 * m ^ 2 + 3.90 * b ^ 2 + selfWHCharge sharp m b := by
      unfold selfWHCharge
      split
      · linarith only
      · linarith only [sq_nonneg (18.5 * m - 3.2 * b), sq_nonneg b]
    change (20 * c + 26.25) * (m + b / 2) ^ 2 / 7 - (25 * c - 26.25) * (X + Y) ^ 2 ≤
      7.5 * (m ^ 2 + F₂ ^ 2 + F₄ ^ 2) + 32 * F₄ ^ 2 + selfWHCharge sharp m b
    linarith only [hm, h₄, hpos, hneg, sq_nonneg (m + b / 2), sq_nonneg (X + Y)]

/-- The two low-mode estimates in (4A.3), with `w = true` for the weak component. -/
theorem self_wh_low (m b F₂ F₄ c : ℝ) (h₂ : F₂ ^ 2 = 3 / 16 * b ^ 2)
    (hc : 4.97 ≤ c) (hc' : c ≤ 4.971) (w : Bool) :
    let d : ℝ := if w then 26.25 else 0
    let k : ℝ := if w then 29 else 17
    (20 * c + d) * (m + b / 2) ^ 2 / 7 -
      (25 * c - d) * (selfZonalC 2 * F₂ + selfZonalC 3 * F₄) ^ 2 ≤
      7.5 * (m ^ 2 + F₂ ^ 2 + F₄ ^ 2) + 32 * F₄ ^ 2 + k * (m + b / 5) ^ 2 := by
  simpa only [selfWHCharge, Bool.false_eq_true, ite_false, ite_mul] using
    self_wh_low_with_charge false m b F₂ F₄ c h₂ hc hc' w

end HarmonicMap
