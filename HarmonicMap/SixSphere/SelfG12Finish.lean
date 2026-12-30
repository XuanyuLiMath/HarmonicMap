module

public import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.Linarith

/-!
# Removing the remaining terms of the localized comparison

III.1.20, `main.tex` lines 9137–9149 and 9237–9246. The lower bound on
the mean coefficient pays for the nonconstant part of the projection
cost, and the height absorbs the odd terms.
-/

public section

namespace HarmonicMap

/-- The nonnegative even terms may be removed after reserving the full mean cost. -/
theorem self_g_twelve_finish {H ro m E X Y T A K F L R v : ℝ}
    (hH : 0.5166 ≤ H) (hm : 7.60 ≤ m) (ho : 0 ≤ ro) (he : 0 ≤ E)
    (hev : 0 ≤ X - Y + T + A + 0.4 * K - 1.353 * F)
    (h : L + (H - 0.5166) * ro +
      ((m - 7.271) * E - 0.0035 * (1 + 6 * E) + X - Y + T + A) +
        0.4 * K - 1.353 * F + R - 0.104 * v - 0.0023 ≤ 0.66) :
    L - 0.0035 + R - 0.104 * v - 0.0023 ≤ 0.66 := by
  linarith only [hev, h, he, mul_le_mul_of_nonneg_right hm he,
    mul_le_mul_of_nonneg_right hH ho]

end HarmonicMap
