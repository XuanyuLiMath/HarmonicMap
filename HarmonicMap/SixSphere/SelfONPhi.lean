module

public import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.NormNum.OfScientific
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Remaining potential for the odd skew mode

III.5F.1 of `main.tex`. After reserving 0.01 r (1 − r), expand at
r = 0.46. Each odd power belongs to a square with its two neighboring
even powers, and the constant remainder is strictly positive.
-/

public section

namespace HarmonicMap

/-- The potential in (AK1) exceeds the 12r used in (ON) by more than 0.57. -/
theorem self_on_phi {r : ℝ} (hr : 0 ≤ r) (hr' : r ≤ 1) :
    0.57 < r + (0.2374 - 3.033 * (1 - r) + (1 - r) ^ 2 *
      (6.065 - 8.278 * r + 12.897 * r ^ 2 + 0.473 * r ^ 3 + 3.733 * r ^ 4)) := by
  let t := r - 0.46
  have h := sub_nonneg.mpr hr'
  apply sub_pos.mp
  calc
    0 < 0.01 * r * (1 - r) + 0.001932350198208 +
        0.00128202603776 * (1 - 10 * t) ^ 2 + 0.555854723424 * t ^ 2 +
        1.02254352 * (2 * t - 3 * t ^ 2) ^ 2 + 0.59071032 * t ^ 4 +
        1.65504 * (t ^ 2 + t ^ 3) ^ 2 + 2.07796 * t ^ 6 := by positivity
    _ = _ := by unfold t; ring

end HarmonicMap
