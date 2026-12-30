module

public import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.Linarith

/-!
# The scalar endpoint comparison for (G8)

III.1.15, `main.tex` lines 8142–8161. Bound the reciprocal expression
at the upper endpoint of the interval for `J`. Below `z = .27` this
already suffices for the constant term. Above it, the endpoint also
maximizes the difference from the lower polynomial.
-/

public section

namespace HarmonicMap

/-- The scalar upper bound from (J4) is strictly below the positive
terms retained in the proof of (G8). -/
theorem self_g_eight_scalar {z J : ℝ} (hz : 0 < z) (hz' : z ≤ 0.44)
    (hj : 0 ≤ J) (hj' : J ≤ 0.0564) :
    z * (1.904 + 0.585 * J - 1.6 / (1 - 0.2407 * z)) <
      0.0621 + 1.02 * J ^ 2 + 0.0409 * J := by
  have hp : 0 < 1 - 0.2407 * z := by linarith only [hz']
  rcases le_total z 0.27 with hlo | hhi
  · have h : z * (1.904 + 0.585 * 0.0564 - 1.6 / (1 - 0.2407 * z)) < 0.0621 := by
      rw [mul_sub, ← mul_div_assoc, sub_lt_comm, lt_div_iff₀ hp]
      linarith only [hlo, sq_nonneg (z - 0.27)]
    linarith only [h, hj, sq_nonneg J, mul_le_mul_of_nonneg_left hj' hz.le]
  · have h : z * (1.904 + 0.585 * 0.0564 - 1.6 / (1 - 0.2407 * z)) < 0.0671 := by
      rw [mul_sub, ← mul_div_assoc, sub_lt_comm, lt_div_iff₀ hp]
      linarith only [hz', sq_nonneg (z - 0.378)]
    linarith only [h, hj', sq_nonneg (J - 0.0564),
      mul_nonneg (sub_nonneg.mpr hhi) (sub_nonneg.mpr hj')]

end HarmonicMap
