module

public import Mathlib.Analysis.Real.Sqrt
import Mathlib.Tactic.Linarith

/-!
# Remaining coefficients with the mixed mean uncompleted

III.1.25, `main.tex` lines 10050–10075. The changed charge leaves
more than .247 on q and a nonnegative additional contribution on U.
-/

public section

namespace HarmonicMap

/-- Transfer the even estimate for (J10) to the uncompleted mean comparison. -/
theorem self_mb_finish {H ro m E X Y T A K F L R v C q U M : ℝ}
    (hH : 0.5166 ≤ H) (hm : M ≤ m - 0.2626 + 0.592)
    (ho : 0 ≤ ro) (he : 0 ≤ E) (hq : 0 ≤ q) (hU : 0 ≤ U)
    (hev : C ≤ (X - 0.416) * q - (Y + (0.504 + T)) * U + A + K + 0.30 * F - 0.893 * L)
    {P : ℝ}
    (h : P + (H - 0.4166) * ro +
      ((m - 0.217) * E - 0.0076 * (1 + 6 * E) - 2.35 * Real.sqrt (E * (q + U)) +
        (X - 0.1684) * q - (Y + (0.2795 + T)) * U + A + K) +
        0.30 * F - 0.893 * L + R - 0.090 * v - 0.0023 ≤ 0.66) :
    P - 0.0076 + R - 0.090 * v - 0.0023 +
      (C + 0.247 * q + (M - 0.592) * E + 0.10 * ro - 2.35 * Real.sqrt (E * (q + U))) ≤
        0.66 := by
  linarith only [hev, h, hq, hU, mul_le_mul_of_nonneg_right hm he,
    mul_le_mul_of_nonneg_right hH ho]

end HarmonicMap
