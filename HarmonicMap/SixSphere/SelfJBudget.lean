module

public import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.Linarith

/-!
# Degree-two budgets for comparisons (J1) and (J2)

III.1.12, `main.tex` lines 7450–7467. Bound the spread at its upper
endpoint and clear the positive denominator. The second budget uses
the chord on the interval from 0.44 to 0.50.
-/

public section

namespace HarmonicMap

/-- The degree-two coefficient in (J1) covers the entire cost. -/
theorem self_j_one_budget {d H θ q : ℝ} (hd : 0 ≤ d) (hd' : d ≤ 0.335)
    (hH : 0.45217 ≤ H) (hH' : H ≤ 0.5186) (hq : 0 ≤ q) (hθ : 0.07 * q ≤ θ * q) :
    0 ≤ (6.09 - 10 * H + 2.00 * θ - 0.43 * d -
      110.6 * (0.098 * d + 0.036) / (12 * H + 3 - 0.60 * d)) * q := by
  have hp : 0 < 12 * H + 3 - 0.60 * 0.335 := by linarith only [hH]
  have h : 110.6 * (0.098 * d + 0.036) / (12 * H + 3 - 0.60 * d) ≤
      6.09 - 10 * H + 2.00 * 0.07 - 0.43 * d := by
    apply le_trans (div_le_div_of_nonneg_left (by linarith only [hd]) hp
      (by linarith only [hd']))
    apply le_trans _ (show 6.09 - 10 * H + 2.00 * 0.07 - 0.43 * 0.335 ≤
      6.09 - 10 * H + 2.00 * 0.07 - 0.43 * d by linarith only [hd'])
    rw [div_le_iff₀ hp]
    linarith only [hd', hH', mul_nonneg (sub_nonneg.mpr hH) (sub_nonneg.mpr hH')]
  linarith only [hθ, mul_le_mul_of_nonneg_right h hq]

/-- The degree-two cost in (J2) loses at most the positive-part correction. -/
theorem self_j_two_budget {z d H θ q : ℝ} (hz' : z ≤ 0.50)
    (hd : 0 ≤ d) (hd' : d ≤ 0.30) (hH : 0.678385 ≤ H)
    (hH' : H ≤ 0.760 + 0.20 * max (z - 0.44) 0) (hq : 0 ≤ q) (hθ : 0.10 * q ≤ θ * q) :
    -(1.5 * max (z - 0.44) 0 * q) ≤ (8.45 - 10 * H + 2.42 * θ - 0.31 * d -
      180.1 * (0.098 * d + 0.036) / (12 * H + 3.27 - 0.51 * d)) * q := by
  set e := max (z - 0.44) 0
  have he : 0 ≤ e := le_max_right _ _
  have he' : e ≤ 0.06 := max_le (by linarith only [hz']) (by linarith only [])
  have hp : 0 < 12 * H + 3.27 - 0.51 * 0.30 := by linarith only [hH]
  have h : 180.1 * (0.098 * d + 0.036) / (12 * H + 3.27 - 0.51 * d) ≤
      8.45 - 10 * H + 2.42 * 0.10 - 0.31 * d + 1.5 * e := by
    apply le_trans (div_le_div_of_nonneg_left (by linarith only [hd]) hp
      (by linarith only [hd']))
    apply le_trans _ (show 8.45 - 10 * H + 2.42 * 0.10 - 0.31 * 0.30 + 1.5 * e ≤
      8.45 - 10 * H + 2.42 * 0.10 - 0.31 * d + 1.5 * e by linarith only [hd'])
    rw [div_le_iff₀ hp]
    linarith only [hd', hH', he', mul_nonneg (sub_nonneg.mpr hH) (sub_nonneg.mpr hH'),
      mul_nonneg he (sub_nonneg.mpr hH'), mul_nonneg he (sub_nonneg.mpr he')]
  linarith only [hθ, mul_le_mul_of_nonneg_right h hq]

end HarmonicMap
