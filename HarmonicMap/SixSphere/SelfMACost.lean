module

public import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

/-!
# The final mean cost in (MA)

III.1.12, lines 7294–7312. Clear both denominators using the sign of the
energy excess. A rational square bounds the spread contribution.
-/

public section

namespace HarmonicMap

/-- Collect the mean comparison without dropping the positive mean term. -/
theorem self_ma_collect {F A o r m k σ e V q U RC Q G d T N R L : ℝ}
    (he : 0 ≤ e) (hr : 0 ≤ r) (ho : 0 < o) (hR : R = 1 + 6 * e)
    (hq : 0 ≤ q) (hU : 0 ≤ U) (h8 : 8 * q ≤ R) (hV : V ≤ 0.63 * d)
    (hl : L ≤ F - A) (hm : 4.79 ≤ m - k - σ)
    (hb : -(0.14 * q) ≤ Q * q + (-G * 0.265 * d * U + T) + N - 0.63 * d * (q + U))
    (hp : RC ≤ R * 0.0106)
    (hg : F + o * r + ((m - k - σ) * e - V * (q + U) - RC + Q * q
      - G * 0.265 * d * U + T + N) ≤ A) : L + 4.6 * e ≤ 0.0281 := by
  linarith only [hl, hg, hp, hb, h8, hR, he, mul_le_mul_of_nonneg_right hm he,
    mul_nonneg ho.le hr, mul_le_mul_of_nonneg_right hV (add_nonneg hq hU)]

/-- The product of relative energy and relative mean is less than one percent. -/
theorem self_ma_cost {z d e : ℝ} (hz : 0 < z) (hz' : z ≤ 0.50) (hd : 0 ≤ d)
    (hc : 1.86 / (1 - 0.2407 * z) - 2.0599 - 0.0093 * z +
        ((-0.1474 + 0.308 * (21 * d / (9 + 23 * d))) / z - 0.04014) * d +
        4.6 * e ≤ 0.0281) :
    z * e < 0.010 := by
  have ha : (0.1474 + 0.04014 * 0.50) * d - 0.0148 ≤
      0.308 * (21 * d / (9 + 23 * d)) * d := by
    rw [← mul_div_assoc, div_mul_eq_mul_div, le_div_iff₀ (by positivity)]
    linarith only [sq_nonneg (2 * 2.61619 * d - 1.16683)]
  have hm : -0.0148 ≤ ((-0.1474 + 0.308 * (21 * d / (9 + 23 * d))) / z - 0.04014) *
      d * z := by
    rw [mul_right_comm, sub_mul, div_mul_cancel₀ _ hz.ne']
    linarith only [ha, mul_le_mul_of_nonneg_right hz' hd]
  have hb : 1.86 * (1 + 0.2407 * z) ≤ 1.86 / (1 - 0.2407 * z) := by
    rw [le_div_iff₀ (by linarith only [hz'])]
    linarith only [sq_nonneg z]
  have h : 4.6 * z * e ≤ 0.228 * z - 0.438 * z ^ 2 + 0.0148 := by
    linarith only [hm, mul_le_mul_of_nonneg_right hc hz.le,
      mul_le_mul_of_nonneg_right hb hz.le, sq_nonneg z]
  linarith only [h, sq_nonneg (2 * 0.438 * z - 0.228)]

end HarmonicMap
