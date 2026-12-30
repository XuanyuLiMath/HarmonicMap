module

public import HarmonicMap.SixSphere.SelfG11Scalar
public import HarmonicMap.SixSphere.SelfG10Exclusion
import Mathlib.Tactic.Linarith

/-!
# The final scalar contradiction in the centered case

III.1.17, `main.tex` lines 8641–8653. Transfer the spread-dependent
loss to its value at one quarter and use the strict scalar bound.
-/

public section

namespace HarmonicMap

/-- Eliminate the normalized centered trial once its positive contribution
and three size costs have been estimated. -/
theorem self_g_eleven_upper {z d R J r T Z : ℝ} (hz : 0 < z) (hz' : z ≤ 0.44)
    (hd₀ : 0 ≤ d) (hd : d ≤ 0.25) (hj : 0 ≤ J) (hj' : J ≤ 0.0616) (hr : r ≤ 0.041)
    (hT : T ≤ 0.0042)
    (hl : 0.0621 + 0.96 * J ^ 2 + 0.0431 * J ≤ 0.168 * d - 0.0143 + 0.055 * (d * R) + Z)
    (h : 1.6 / (1 - 0.2407 * z) - 1.8787 - 0.008 * z +
      (0.0023 + 0.308 * (21 * d / (9 + 23 * d)) + 0.055 * R) * d / z -
        0.0375 * d + Z / z - (0.585 * J + 0.13 * r + 1.58 * T) ≤ 0) : False := by
  have hbase := self_g_ten_tangent hd₀
  have hz2 := mul_le_mul_of_nonneg_left hz' hz.le
  have hbound := self_g_eleven_scalar hz hz' hj hj'
  have hm := mul_le_mul_of_nonneg_right h hz.le
  simp only [sub_mul, add_mul, div_mul_cancel₀ _ hz.ne', zero_mul] at hm
  linarith only [hm, hbase, hbound, hz, hz2, hl, mul_le_mul_of_nonneg_right hd hz.le,
    mul_le_mul_of_nonneg_right hr hz.le, mul_le_mul_of_nonneg_right hT hz.le]

end HarmonicMap
