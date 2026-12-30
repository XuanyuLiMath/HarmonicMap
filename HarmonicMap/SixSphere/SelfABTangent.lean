module

public import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.Linarith

/-!
# Scalar exclusions for comparisons A and B

III.1.10, `main.tex` lines 7065–7075 and 7083–7094. Comparison A
uses the spread at the lower endpoint. Comparison B bounds the
spread contribution below by `-0.031` throughout the energy interval.
-/

public section

namespace HarmonicMap

/-- The left side of comparison A exceeds the necessary bound at spread
at least `0.335`. -/
theorem self_a_tangent {z d : ℝ} (hz : 0 < z) (hz' : z ≤ 0.56)
    (hd : 0.335 ≤ d) (hd' : d ≤ 0.36) :
    0.0067 < 1.28 / (1 - 0.2407 * z) - 1.6355 - 0.00596 * z +
      ((0.1759 + 0.308 * (21 * d / (9 + 23 * d))) / z - 0.03415) * d := by
  have ha : 0.421 ≤ 21 * d / (9 + 23 * d) := by
    rw [le_div_iff₀ (by linarith only [hd])]
    linarith only [hd]
  have hm : 0.1023 / z ≤ (0.1759 + 0.308 * (21 * d / (9 + 23 * d))) / z * d := by
    rw [div_mul_eq_mul_div, div_le_div_iff_of_pos_right hz]
    linarith only [hd, mul_le_mul_of_nonneg_right ha (show 0 ≤ d by linarith only [hd])]
  have hp : 0 < 1 - 0.2407 * z := by linarith only [hz']
  have hb : 1.658 < 1.28 / (1 - 0.2407 * z) + 0.1023 / z := by
    rw [div_add_div _ _ hp.ne' hz.ne', lt_div_iff₀ (mul_pos hp hz)]
    linarith only [sq_nonneg
      (2 * 1.658 * 0.2407 * z - (1.658 + 0.1023 * 0.2407 - 1.28))]
  linarith only [hm, hb, hz', hd']

/-- Comparison B excludes the upper interval of normalized energy after A. -/
theorem self_b_tangent {z d : ℝ} (hz : 0.50 ≤ z) (hz' : z ≤ 0.56)
    (hd : 0 ≤ d) (hd' : d ≤ 0.335) :
    0.0106 + (0.03 + 2 * (z - 0.50)) / 8 <
      1.86 / (1 - 0.2407 * z) - 2.0599 - 0.0093 * z +
        ((-0.1474 + 0.308 * (21 * d / (9 + 23 * d))) / z - 0.04014) * d := by
  have ha : (0.1474 + 0.04014 * 0.56) * d - 0.031 * 0.50 ≤
      0.308 * (21 * d / (9 + 23 * d)) * d := by
    rw [← mul_div_assoc, div_mul_eq_mul_div, le_div_iff₀ (by linarith only [hd])]
    linarith only [sq_nonneg (d - 0.228), hd']
  have hm : 0.04014 * d - 0.031 ≤ (-0.1474 + 0.308 * (21 * d / (9 + 23 * d))) / z * d := by
    rw [div_mul_eq_mul_div, le_div_iff₀ (by linarith only [hz])]
    linarith only [ha, hz, mul_le_mul_of_nonneg_right hz' hd]
  have hb : 0.0106 + (0.03 + 2 * (z - 0.50)) / 8 + 2.0599 + 0.0093 * z + 0.031 <
      1.86 / (1 - 0.2407 * z) := by
    rw [lt_div_iff₀ (by linarith only [hz'])]
    linarith only [hz, sq_nonneg (z - 0.50)]
  linarith only [hm, hb]

end HarmonicMap
