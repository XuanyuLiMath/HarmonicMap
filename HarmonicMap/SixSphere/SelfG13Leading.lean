module

public import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Leading terms for the improved stress variation

III.1.21, `main.tex` lines 9263–9423. Multiply the comparison by z
before rounding the coefficient of d and the z-dependent cost.
-/

public section

namespace HarmonicMap

/-- The incident-pair gain P enters (J8) with its full coefficient. -/
theorem self_g_thirteen_leading {z d A P T : ℝ} (hz : 0 < z) (hz' : z ≤ 0.44)
    (hd : 0 ≤ d)
    (h : 0.425 * (4 / (1 - 13 * z / 54) - 2.898 - 0.576 / 27 * z)
      + (0.852 + 0.308 * A - 0.02 * z - 0.425 * (2.268 + 0.042 * z)) * (d / z) - 0.0078
      + ((13 * 0.425 * 0.030 * d - (2.669 * T + 0.01157 * d)) + P) / z
      + 7 * 0.425 * 0.030 - (0.004 + 1.803 * T) ≤ 0.66) :
    (0.042 + 0.308 * A) * d - 2.669 * T + P ≤
      z * (1.8142 + 0.0091 * 0.44 + 0.0379 * d + 1.803 * T - 1.7 / (1 - 0.2407 * z)) := by
  have hc : 4 / (1 - 0.2407 * z) ≤ 4 / (1 - 13 * z / 54) :=
    div_le_div_of_nonneg_left (by norm_num) (by linarith only [hz']) (by linarith only [hz])
  have ha : 1.7 / (1 - 0.2407 * z) ≤ 0.425 * (4 / (1 - 13 * z / 54)) :=
    (le_of_eq (by ring)).trans (mul_le_mul_of_nonneg_left hc (by norm_num))
  rw [← mul_div_assoc] at h
  have ht := mul_le_mul_of_nonneg_left h hz.le
  simp only [mul_add, mul_sub, mul_div_cancel₀ _ hz.ne'] at ht
  linarith only [ht, mul_le_mul_of_nonneg_left ha hz.le, hd, mul_nonneg hz.le hd,
    mul_le_mul_of_nonneg_left hz' hz.le, hz]

end HarmonicMap
