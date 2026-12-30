module

public import HarmonicMap.SixSphere.SelfG8Scalar
import Mathlib.Tactic.Linarith

/-!
# The final scalar contradiction in the centered case

III.1.15, `main.tex` lines 8140–8161. Transfer the spread-dependent
loss to its value at one quarter and use the strict scalar bound.
-/

public section

namespace HarmonicMap

/-- Eliminate the normalized centered trial once its positive contribution
and three size costs have been estimated. -/
theorem self_g_eight_upper {z d R J r T Z : ℝ} (hz : 0 < z) (hz' : z ≤ 0.44)
    (hd : 0.25 ≤ d) (hj : 0 ≤ J) (hj' : J ≤ 0.0564) (hr : r ≤ 0.0421)
    (hT : T ≤ 0.00425)
    (hl : 0.0621 + 1.02 * J ^ 2 + 0.0409 * J ≤ 0.02797 + 0.055 * (d * R) + Z)
    (h : 1.6 / (1 - 0.2407 * z) - 1.8787 - 0.008 * z +
      (0.0023 + 0.308 * (21 * d / (9 + 23 * d)) + 0.055 * R) * d / z -
        0.0375 * d + Z / z - (0.585 * J + 0.13 * r + 1.58 * T) ≤ 0) : False := by
  have hd0 : 0 ≤ d := by linarith only [hd]
  have ha : 21 / 59 ≤ 21 * d / (9 + 23 * d) := by
    rw [le_div_iff₀ (by linarith only [hd])]
    linarith only [hd]
  have hbase : 0.02797 + 0.0375 * z * (d - 0.25) ≤
      (0.0023 + 0.308 * (21 * d / (9 + 23 * d))) * d := by
    linarith only [mul_le_mul_of_nonneg_right ha hd0, hd,
      mul_le_mul_of_nonneg_right hz' (sub_nonneg.mpr hd)]
  have hz2 := mul_le_mul_of_nonneg_left hz' hz.le
  have hbound := self_g_eight_scalar hz hz' hj hj'
  have hm := mul_le_mul_of_nonneg_right h hz.le
  simp only [sub_mul, add_mul, div_mul_cancel₀ _ hz.ne', zero_mul] at hm
  linarith only [hm, hbase, hbound, hz, hz2, hl, mul_le_mul_of_nonneg_right hr hz.le,
    mul_le_mul_of_nonneg_right hT hz.le]

end HarmonicMap
