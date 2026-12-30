module

public import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Lower tangents for the third exclusion

III.1.9, `main.tex` lines 6620–6642. On the entire spread interval the
lower bound `A_* ≥ 0.498` already suffices to dominate the spread slope
of the interpolated cost. At spread 0.47 use tangents at 0.60 and 0.82.
-/

public section

namespace HarmonicMap

private theorem third_reciprocal {x y : ℝ} (hx : 0 < x) (hy : 0 < y) :
    (2 * y - x) / y ^ 2 ≤ 1 / x := by
  rw [div_le_div_iff₀ (sq_pos_of_pos hy) hx]
  linarith only [sq_nonneg (x - y)]

private theorem third_reference {z : ℝ} (hz : 0 < z) (hz' : z ≤ 0.94) :
    0.049 + ((max 0.60 z - 0.60) / 0.34) * (0.107 - 0.049) <
      1.2 / (1 - 0.2407 * z) - 1.6158 - 0.0056 * z + 0.1848 / z := by
  have hp : 0 < 1 - 0.2407 * z := by linarith only [hz']
  rcases le_total z 0.60 with h | h
  · rw [max_eq_left h]
    have ha := third_reciprocal hp (by norm_num : (0 : ℝ) < 1 - 0.2407 * 0.60)
    have hb := third_reciprocal hz (by norm_num : (0 : ℝ) < 0.60)
    ring_nf at ha hb ⊢
    linarith only [ha, hb, h]
  · rw [max_eq_right h]
    have ha := third_reciprocal hp (by norm_num : (0 : ℝ) < 1 - 0.2407 * 0.82)
    have hb := third_reciprocal hz (by norm_num : (0 : ℝ) < 0.82)
    ring_nf at ha hb ⊢
    linarith only [ha, hb, h, hz']

/-- The interpolated upper bound on `T₃` lies strictly below the first line of (25). -/
theorem self_third_tangents {z d : ℝ} (hz : 0 < z) (hz' : z ≤ 0.94)
    (hd : 0.47 ≤ d) (_hd' : d ≤ 0.75) :
    0.049 + ((max 0.60 z - 0.60) / 0.34) * (0.107 - 0.049) + 0.324 * (d - 0.47) <
      1.2 / (1 - 0.2407 * z) - 1.600 - 0.0056 * z +
        ((0.2399 + 0.308 * (21 * d / (9 + 23 * d))) / z - 0.0336) * d := by
  have ha : 0.498 ≤ 21 * d / (9 + 23 * d) := by
    rw [le_div_iff₀ (by linarith only [hd])]
    linarith only [hd]
  have hm : 0.1848 / z + (0.324 + 0.0336) * (d - 0.47) ≤
      (0.2399 + 0.308 * (21 * d / (9 + 23 * d))) / z * d := by
    rw [div_mul_eq_mul_div, le_div_iff₀ hz]
    linarith only [div_mul_cancel₀ (0.1848 : ℝ) hz.ne', hd,
      mul_le_mul_of_nonneg_right ha (show 0 ≤ d by linarith only [hd]),
      mul_le_mul_of_nonneg_right hz' (sub_nonneg.mpr hd)]
  linarith only [hm, third_reference hz hz']

end HarmonicMap
