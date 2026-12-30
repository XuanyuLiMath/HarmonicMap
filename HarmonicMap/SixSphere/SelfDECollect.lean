module

public import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.Linarith

/-!
# Collecting contributions to (3A.1)

III.3A.1, `main.tex` lines 11852–11885. The projection reserve
costs .011 plus .066 times the normalized mean mass.
-/

public section

namespace HarmonicMap

/-- Combine the scalar leading, mean, projection, odd and even estimates. -/
theorem self_de_collect
    {F A H X r m k e V q U RC Q G d T N Y R L C gain coeff : ℝ}
    (he : 0 ≤ e) (hr : 0 ≤ r) (hH : 0.9045 ≤ H) (hX : X ≤ 1.754)
    (hR : R = 1 + 6 * e) (hq : 0 ≤ q) (hU : 0 ≤ U) (hV : V ≤ 0.113)
    (hl : L ≤ F - A + Y) (hm : coeff ≤ m - k - 7 - 0.066)
    (hb : C ≤ (Q - 0.113) * q - (G * 0.265 * d + 0.113) * U + T + N + gain)
    (hp : RC ≤ R * 0.011)
    (hg : F + (H - 0.10 - 13 / 44 * 0.44 * (X - 1)) * r +
      ((m - k - 7) * e - V * (q + U) - RC + Q * q - G * 0.265 * d * U + T + N + gain) ≤ A - Y) :
    L - 0.011 + 0.70 * r + C + coeff * e ≤ 0 := by
  have ho : 0.70 ≤ H - 0.10 - 13 / 44 * 0.44 * (X - 1) := by linarith only [hH, hX]
  rw [hR] at hp
  linarith only [hl, hg, hp, hb, he, mul_le_mul_of_nonneg_right hm he,
    mul_le_mul_of_nonneg_right ho hr, mul_le_mul_of_nonneg_right hV (add_nonneg hq hU)]

end HarmonicMap
