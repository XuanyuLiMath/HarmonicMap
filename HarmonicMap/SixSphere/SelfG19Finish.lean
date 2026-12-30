module

public import HarmonicMap.SixSphere.SelfG19Coefficients
import Mathlib.Tactic.Linarith

/-!
# Remaining coefficients with the mixed mean uncompleted

III.1.27, `main.tex` lines 10367–10379. Complete the mixed mean
square after reserving .885 on the higher even degrees.
-/

public section

namespace HarmonicMap

/-- Transfer the even estimate for (J10) to the uncompleted mean comparison. -/
theorem self_g_nineteen_finish {H ro m E X Y T A K F L R v C q U M Z : ℝ}
    (hH : 0.5166 ≤ H) (hm : M ≤ m)
    (ho : 0 ≤ ro) (he : 0 ≤ E) (hq : 0 ≤ q) (hU : 0 ≤ U)
    (hev : C ≤ (X - 0.416) * q - (Y + (0.504 + T)) * U + A + K + 0.30 * F - 0.893 * L)
    {P : ℝ}
    (h : P + (H - 0.5166) * ro +
      ((m - 0.217) * E - 0.0177 * Z * (1 + 6 * E) - 2.35 * Real.sqrt (E * (q + U)) +
        (X - 0.160) * q - (Y + (0.248 + T)) * U + A + K) +
        0.30 * F - 0.893 * L + R - 0.0675 * (1 - 2.51 * v) * v - 0.0023 ≤ 0.66) :
    P - 0.0023 +
      (R - 0.0675 * (1 - 2.51 * v) * v + C - 0.085 * q - 0.085 * U +
        (M - 4.267) * E - 0.0177 * Z * (1 + 6 * E)) ≤ 0.66 := by
  linarith only [hev, h, mul_le_mul_of_nonneg_right hm he,
    mul_le_mul_of_nonneg_right hH ho, self_g_nineteen_young he hq hU]

end HarmonicMap
