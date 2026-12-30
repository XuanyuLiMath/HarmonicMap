module

public import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.Linarith

/-!
# Collecting the remaining terms of (J10)

III.1.23, `main.tex` lines 9529–9750. Retain the degree-two gain, higher
even mass, mean and odd excess in the final inequality.
-/

public section

namespace HarmonicMap

/-- The mean and the height pay the varying projection loss and the odd charge. -/
theorem self_g_fifteen_finish {H ro m E X Y T A K F L R v C : ℝ}
    (hH : 0.5166 ≤ H) (hm : 9.57 ≤ m) (ho : 0 ≤ ro) (he : 0 ≤ E)
    (hev : C ≤ X - Y + T + A + 0.30 * K - 0.893 * F)
    (h : L + (H - 0.4166) * ro +
      ((m - 5.617) * E - 0.0076 * (1 + 6 * E) + X - Y + T + A) +
        0.30 * K - 0.893 * F + R - 0.090 * v - 0.0023 ≤ 0.66) :
    L - 0.0076 + R - 0.090 * v - 0.0023 + (C + 3.2 * E + 0.10 * ro) ≤ 0.66 := by
  linarith only [hev, h, he, mul_le_mul_of_nonneg_right hm he,
    mul_le_mul_of_nonneg_right hH ho]

end HarmonicMap
