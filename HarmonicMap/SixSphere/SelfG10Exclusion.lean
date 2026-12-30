module

public import HarmonicMap.SixSphere.SelfG10Upper
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-!
# The two-axis contradiction

III.1.17, `main.tex` lines 8585–8614. The diagonal improvement in (J6)
and the stronger lower bound for the pair term suffice with the leading
constant and pair coefficient from (J3). Split the scalar comparison at
the sum .515 of the two smallest axes.
-/

public section

namespace HarmonicMap

/-- The rounded tangent used for both trials in III.1.17. -/
theorem self_g_ten_tangent {d : ℝ} (hd : 0 ≤ d) :
    0.168 * d - 0.0143 ≤ (0.0023 + 0.308 * (21 * d / (9 + 23 * d))) * d := by
  rw [add_mul, ← mul_div_assoc, div_mul_eq_mul_div, ← sub_le_iff_le_add',
    le_div_iff₀ (by linarith only [hd])]
  linarith only [sq_nonneg (d - 1.1624 / (2 * 2.6569))]

/-- The comparison from the two small axes contradicts the lower bound in
both intervals for their sum. -/
theorem self_g_ten_exclusion {z d R l b w Z : ℝ} (hz : 0 < z) (hd : d < 0.25)
    (hd₀ : 0 ≤ d) (hb : 0.418 ≤ b) (hz' : z ≤ 0.44)
    (hd' : (2 - b) ^ 2 / 10 + (2 * b * w - b ^ 2) / 14 ≤ d)
    (hR : 0.0455 + 0.31 * l ≤ d * R)
    (hZ : 0.06394 - 0.06275 * w - (0.00433 + 0.00408 * w) / b ≤ Z)
    (hl : let Y := 0.168 * ((2 - b) ^ 2 / 10 + (2 * b * w - b ^ 2) / 14) - 0.0143 +
        0.073 * (0.0455 + 0.31 * l) + 0.06394 - 0.06275 * w - (0.00433 + 0.00408 * w) / b
      0.04710 ≤ Y ∧ (b ≤ 0.515 → 0.04830 ≤ Y))
    (h : 1.6 / (1 - 0.2407 * z) - 1.8782 - 0.008 * z +
      (0.0023 + 0.308 * (21 * d / (9 + 23 * d)) + 0.073 * R) * d / z -
      0.0375 * d + Z / z +
      ((0.293 + 0.255 * z) * 0.05 - (1.435 + 0.139) * (0.0025 / b)) ≤ 0) : False := by
  have hmax := self_g_ten_upper hb hz hz' hl.1 hl.2
  have hm := mul_le_mul_of_nonneg_right h hz.le
  simp only [sub_mul, add_mul, div_mul_cancel₀ _ hz.ne', zero_mul] at hm
  have ht := self_g_ten_tangent hd₀
  simp only [div_eq_mul_inv] at hmax hm ht hZ
  linarith only [hmax, hm, ht, hd', hR, hZ, mul_le_mul_of_nonneg_right hd.le hz.le, sq_nonneg z]

end HarmonicMap
