module

public import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.Linarith

/-!
# The seventh comparison on the upper energy interval

III.1.9, `main.tex` lines 6888–6907. Clear the denominators of the
spread term, then complete a square using both endpoints of the
energy interval.
-/

public section

namespace HarmonicMap

/-- On the remaining upper interval the left side of the necessary comparison
exceeds the cost per unit of normalized energy. -/
theorem self_seventh_tangent {z d : ℝ} (hz : 0.56 ≤ z) (hz' : z ≤ 0.665)
    (hd : 0 ≤ d) (hd' : d ≤ 0.36) :
    0.0135 < 1.92 / (1 - 0.2407 * z) - 2.1804 - 0.00894 * z +
      ((-0.1134 + 0.308 * (21 * d / (9 + 23 * d))) / z - 0.04190) * d := by
  have ha : (0.1134 + 0.04190 * 0.665) * d - 0.018 * 0.56 ≤
      0.308 * (21 * d / (9 + 23 * d)) * d := by
    rw [← mul_div_assoc, div_mul_eq_mul_div, le_div_iff₀ (by linarith only [hd])]
    linarith only [sq_nonneg (d - 0.161), hd']
  have hm : 0.04190 * d - 0.018 ≤ (-0.1134 + 0.308 * (21 * d / (9 + 23 * d))) / z * d := by
    rw [div_mul_eq_mul_div, le_div_iff₀ (by linarith only [hz])]
    linarith only [ha, hz, mul_le_mul_of_nonneg_right hz' hd]
  have hb : 0.0135 + 2.1804 + 0.00894 * z + 0.018 < 1.92 / (1 - 0.2407 * z) := by
    rw [lt_div_iff₀ (by linarith only [hz'])]
    linarith only [hz, sq_nonneg (z - 0.56)]
  linarith only [hm, hb]

end HarmonicMap
