module

public import Mathlib.Analysis.Real.Sqrt
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# Mean cost on the mixed input in (G18)

III.1.26, `main.tex` lines 10173–10193. Split the mean coefficient
5.4 into 4.19 and 1.21. The first square costs .200 on the
complement of the mixed input, the second .056 on the full mass.
-/

open scoped Real

public section

namespace HarmonicMap

/-- The leading mean contraction omits the mixed quadratic mass q'. -/
theorem self_g_eighteen_mean_cost {t e q q' U X : ℝ} (ht : 0 ≤ t) (he : 0 ≤ e)
    (hq' : 0 ≤ q') (hq : q' ≤ q) (hU : 0 ≤ U)
    (hX : X ^ 2 ≤ 1.83 ^ 2 * ((t * e) * (t * (q - q' + U)))) :
    X + t * (0.451 * √(e * (q + U)) + 0.062 * √(e * q)) ≤
      5.4 * (t * e) + 0.256 * (t * (q + U)) - 0.200 * (t * q') := by
  have hP : 0 ≤ q - q' + U := add_nonneg (sub_nonneg.mpr hq) hU
  have hQ : 0 ≤ q + U := add_nonneg (hq'.trans hq) hU
  have hx : X ≤ 4.19 * (t * e) + 0.200 * (t * (q - q' + U)) := by
    apply le_of_sq_le_sq _ (by positivity)
    linarith only [hX, mul_nonneg (mul_nonneg ht he) (mul_nonneg ht hP),
      sq_nonneg (4.19 * (t * e) - 0.200 * (t * (q - q' + U)))]
  have hy : 0.513 * √(e * (q + U)) ≤ 1.21 * e + 0.056 * (q + U) := by
    apply le_of_sq_le_sq _ (by positivity)
    linarith only [Real.sq_sqrt (mul_nonneg he hQ), mul_nonneg he hQ,
      sq_nonneg (1.21 * e - 0.056 * (q + U))]
  have hz : √(e * q) ≤ √(e * (q + U)) :=
    Real.sqrt_le_sqrt (mul_le_mul_of_nonneg_left (le_add_of_nonneg_right hU) he)
  linarith only [hx, mul_le_mul_of_nonneg_left hy ht, mul_le_mul_of_nonneg_left hz ht]

end HarmonicMap
