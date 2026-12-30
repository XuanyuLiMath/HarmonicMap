module

public import Mathlib.Analysis.Real.Sqrt
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity

/-!
# The cubic source in the moment estimate

III.3E.3, `main.tex` lines 13283–13308. Apply the fourth moment bound
on η and (M.3) to the squared source estimate (RE14), then take the
square root to obtain the final line of (M.6).
-/

public section

namespace HarmonicMap

/-- The normalized source bound in (M.6), with F the squared norm of P₃₃. -/
theorem self_moment_six_source {s v p η F D : ℝ}
    (hv : 0 ≤ v) (hs : 0 ≤ s) (hs' : s ≤ 1)
    (hη : |η| ≤ Real.sqrt (35 / 9) * Real.sqrt v) (hp : p ^ 2 ≤ 17 * v)
    (hF₀ : 0 ≤ F) (hF : F ≤ s * v * (0.708 - 1932 / 693 * η + 6.72 * p ^ 2))
    (hD : 0 < D) :
    Real.sqrt F / D ≤ Real.sqrt v * (Real.sqrt (0.708 + 5.50 * Real.sqrt v + 114.24 * v) / D) := by
  have hc : 1932 / 693 * Real.sqrt (35 / 9) ≤ 5.50 := by
    apply le_of_sq_le_sq _ (by norm_num)
    rw [mul_pow, Real.sq_sqrt (by norm_num)]
    norm_num
  have hb : 0.708 - 1932 / 693 * η + 6.72 * p ^ 2 ≤
      0.708 + 5.50 * Real.sqrt v + 114.24 * v := by
    linarith only [hp, (abs_le.mp hη).1, mul_le_mul_of_nonneg_right hc (Real.sqrt_nonneg v)]
  have hn : 0 ≤ 0.708 + 5.50 * Real.sqrt v + 114.24 * v := by positivity
  rw [← mul_div_assoc]
  apply div_le_div_of_nonneg_right _ hD.le
  apply le_of_sq_le_sq _ (by positivity)
  rw [Real.sq_sqrt hF₀, mul_pow, Real.sq_sqrt hv, Real.sq_sqrt hn]
  refine (hF.trans (mul_le_mul_of_nonneg_left hb (mul_nonneg hs hv))).trans ?_
  exact mul_le_mul_of_nonneg_right (mul_le_of_le_one_left hv hs') hn

end HarmonicMap
