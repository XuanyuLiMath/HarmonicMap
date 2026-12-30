module

public import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity

/-!
# The upper expression in (G10)

In `main.tex` III.1.17, lines 8575–8614, use the sum of the last
two axes to bound the reciprocal correction. Complete the square
at the two thresholds supplied by the lower estimate.
-/

public section

namespace HarmonicMap

/-- The upper expression lies strictly below the two-axis contribution. -/
theorem self_g_ten_upper {b z Y : ℝ} (hb : 0.418 ≤ b) (hz : 0 < z) (hz' : z ≤ 0.44)
    (hl : 0.04710 ≤ Y) (hl' : b ≤ 0.515 → 0.04830 ≤ Y) :
    (1.8782 + 0.0375 * 0.25 - 0.05 * 0.293 + 1.574 * 0.0025 / b -
      1.6 / (1 - 0.2407 * z)) * z < Y := by
  let C := fun r : ℝ => 1.8782 + 0.0375 * 0.25 - 0.05 * 0.293 + 1.574 * 0.0025 / r
  have hw : 0 < 1 - 0.2407 * z := by linarith only [hz']
  have h {r B : ℝ} (hr : 0 < r) (hr' : r ≤ b) (hB : B ≤ Y)
      (hd : (C r - 1.6 + 0.2407 * B) ^ 2 < 4 * (0.2407 * C r) * B) :
      (C b - 1.6 / (1 - 0.2407 * z)) * z < Y := by
    have hc : C b ≤ C r := add_le_add le_rfl
      (div_le_div_of_nonneg_left (by norm_num) hr hr')
    refine lt_of_le_of_lt (mul_le_mul_of_nonneg_right (sub_le_sub hc le_rfl) hz.le)
      (lt_of_lt_of_le ?_ hB)
    rw [mul_comm _ z, mul_sub, ← mul_div_assoc, sub_lt_comm, lt_div_iff₀ hw]
    have hp : 0 < 4 * (0.2407 * C r) := by
      have hC : 0 < C r := by
        unfold C
        exact add_pos (by norm_num) (by positivity)
      positivity
    apply lt_of_mul_lt_mul_left _ hp.le
    linarith only [hd, sq_nonneg (2 * 0.2407 * C r * z - (C r - 1.6 + 0.2407 * B))]
  rcases le_total b 0.515 with hs | hs
  · exact h (by norm_num) hb (hl' hs) (by norm_num [C])
  · exact h (by norm_num) hs hl (by norm_num [C])

end HarmonicMap
