module

public import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.Linarith

/-!
# Retaining the harmonic masses in the comparison

III.1.22, `main.tex` lines 9433–9506. After paying the projection
and variance costs there are four terms to retain in (J9).
-/

public section

namespace HarmonicMap

/-- Combine the scalar leading, mean, projection, odd and even estimates. -/
theorem self_g_fourteen_collect
    {F A H X r m k e V q U RC Q G d T N Y R L : ℝ}
    (he : 0 ≤ e) (hr : 0 ≤ r) (hH : 0.9045 ≤ H) (hX : X ≤ 1.754)
    (hR : R = 1 + 6 * e) (hq : 0 ≤ q) (hU : 0 ≤ U) (hV : V ≤ 0.113)
    (hl : L ≤ F - A + Y) (hm : 10.8 ≤ m - k)
    (hb : 0 ≤ (Q - 0.113 - 0.5) * q - (G * 0.265 * d + 0.113 + 2) * U + T + N)
    (hp : RC ≤ R * 0.011)
    (hg : F + (H - 0.10 - 13 / 44 * 0.44 * (X - 1)) * r +
      ((m - k - 7) * e - V * (q + U) - RC + Q * q - G * 0.265 * d * U + T + N) ≤ A - Y) :
    L - 0.011 + 0.70 * r + 0.5 * q + 2 * U + 3.7 * e ≤ 0 := by
  have ho : 0.70 ≤ H - 0.10 - 13 / 44 * 0.44 * (X - 1) := by linarith only [hH, hX]
  rw [hR] at hp
  linarith only [hl, hg, hp, hb, he, mul_le_mul_of_nonneg_right hm he,
    mul_le_mul_of_nonneg_right ho hr, mul_le_mul_of_nonneg_right hV (add_nonneg hq hU)]

end HarmonicMap
