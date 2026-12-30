module

public import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.Linarith

/-!
# The scalar endpoint comparison for (G11)

III.1.17, `main.tex` lines 8641–8653. Bound the reciprocal expression
at the upper endpoint of the interval for `J`. Below `z = .27` this
already suffices for the constant term. Above it, the tangent to the lower polynomial
at .059 has slope smaller than .585 z.
-/

public section

namespace HarmonicMap

/-- The scalar upper bound from (J4) is strictly below the positive
terms retained in the proof of (G11). -/
theorem self_g_eleven_scalar {z J : ℝ} (hz : 0 < z) (hz' : z ≤ 0.44)
    (hj : 0 ≤ J) (hj' : J ≤ 0.0616) :
    z * (1.904 + 0.585 * J - 1.6 / (1 - 0.2407 * z)) <
      0.0621 + 0.96 * J ^ 2 + 0.0431 * J := by
  have hp : 0 < 1 - 0.2407 * z := by linarith only [hz']
  rcases le_total z 0.27 with hlo | hhi
  · have h : z * (1.904 + 0.585 * 0.0616 - 1.6 / (1 - 0.2407 * z)) < 0.0621 := by
      rw [mul_sub, ← mul_div_assoc, sub_lt_comm, lt_div_iff₀ hp]
      linarith only [hlo, sq_nonneg (z - 0.27)]
    linarith only [h, hj, sq_nonneg J, mul_le_mul_of_nonneg_left hj' hz.le]
  · have h : z * (1.904 + 0.585 * 0.0616 - 1.6 / (1 - 0.2407 * z)) < 0.0681 := by
      rw [mul_sub, ← mul_div_assoc, sub_lt_comm, lt_div_iff₀ hp]
      linarith only [hz, hz', sq_nonneg (z - 0.38164)]
    linarith only [h, hj', sq_nonneg (J - 0.059),
      mul_nonneg (sub_nonneg.mpr hhi) (sub_nonneg.mpr hj')]

end HarmonicMap
