module

public import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.NormNum.OfScientific
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# The potential remainder in (AK1)

III.5A.2 of `main.tex`. Center at three quarters and group each odd
power with the two adjacent even powers to form a square.
-/

public section

namespace HarmonicMap

/-- The remainder φ in the strong degree-one potential is nonnegative. -/
theorem self_ak_phi {r : ℝ} (hr : 0 ≤ r) (hr' : r ≤ 1) :
    0 ≤ 0.2374 - 3.033 * (1 - r) + (1 - r) ^ 2 *
      (6.065 - 8.278 * r + 12.897 * r ^ 2 + 0.473 * r ^ 3 + 3.733 * r ^ 4) := by
  let t := 4 * r - 3
  have h := sub_nonneg.mpr hr'
  calc
    0 ≤ 0.01 * r * (1 - r) + (80414 + 61915 * (2 - 3 * t) ^ 2 +
        408855 * t ^ 2 + 1796660 * (t + t ^ 2) ^ 2 +
        379870 * t ^ 4 + 32685 * (6 * t ^ 2 + t ^ 3) ^ 2 + 4645 * t ^ 6) /
        40960000 := by positivity
    _ = _ := by unfold t; ring

end HarmonicMap
