module

public import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.Linarith

/-!
# The fifth comparison on the upper energy interval

III.1.9, `main.tex` lines 6746–6757. Complete a square in the spread
at fixed `z`. The remaining quadratic in `z` is concave, so the two
endpoints give a uniform lower bound.
-/

public section

namespace HarmonicMap

/-- The upper chord for `T₄` is strictly below the necessary comparison in (G3). -/
theorem self_fifth_tangent {z d : ℝ} (hz : 0.665 ≤ z) (hz' : z ≤ 0.94)
    (hd : 0 ≤ d) (hd' : d ≤ 0.47) :
    0.022 + 0.038 * d + 0.29 * (z - 0.665) <
      1.88 / (1 - 0.2407 * z) - 2.1946 - 0.00875 * z +
        ((-0.0543 + 0.308 * (21 * d / (9 + 23 * d))) / z - 0.042) * d := by
  have ha : 1.05 * d ≤ 21 * d / (9 + 23 * d) := by
    rw [le_div_iff₀ (by linarith only [hd])]
    linarith only [hd, mul_le_mul_of_nonneg_right hd' hd]
  have hm : 0.08 * d - 0.014 ≤ (-0.0543 + 0.308 * (21 * d / (9 + 23 * d))) / z * d := by
    rw [div_mul_eq_mul_div, le_div_iff₀ (by linarith only [hz])]
    linarith only [mul_le_mul_of_nonneg_right ha hd,
      sq_nonneg (0.3234 * d - 0.02715 - 0.04 * z), hz, hz',
      mul_nonneg (sub_nonneg.mpr hz) (sub_nonneg.mpr hz')]
  have hb : 0.022 + 0.29 * (z - 0.665) + 2.1946 + 0.00875 * z + 0.014 <
      1.88 / (1 - 0.2407 * z) := by
    rw [lt_div_iff₀ (by linarith only [hz'])]
    linarith only [hz, sq_nonneg (z - 0.665)]
  linarith only [hm, hb]

end HarmonicMap
