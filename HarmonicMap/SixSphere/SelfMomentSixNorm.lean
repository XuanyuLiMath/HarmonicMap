module

public import Mathlib.Analysis.Real.Sqrt
import Mathlib.Algebra.BigOperators.Field
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-!
# The norm of the centered cubic shift

III.3E.3, `main.tex` lines 13283–13307. Use Young's inequality with
weight four on the two terms of B in (M.4), then apply the centered
source estimate of (FI3) and the Frobenius bound on the diagonal.
-/

open Finset

public section

namespace HarmonicMap

/-- The squared Frobenius bound for B in (M.6). -/
theorem self_moment_six_norm (M C : Fin 6 → ℝ) {v s η : ℝ}
    (hv : 0 ≤ v) (hs : 0 ≤ s) (hs' : s ≤ 1) (hη : |η| ≤ 0.48)
    (hM : 1.86 ^ 2 * (∑ i, M i ^ 2) ≤ 7 * v)
    (hC : (∑ i, (C i - (∑ j, C j) / 6) ^ 2) ≤ s * v * (18.8 + 8.4 * η)) :
    let σ := Real.sqrt (32 / 2079)
    let B := fun i => M i / (84 * σ) - Real.sqrt 6 * (C i - (∑ j, C j) / 6) / 23.36
    (∑ i, B i ^ 2) ≤ 6 * 0.264 ^ 2 * v := by
  intro σ B
  have hc : (∑ i, (C i - (∑ j, C j) / 6) ^ 2) ≤ v * 22.832 := by
    have h : 18.8 + 8.4 * η ≤ 22.832 := by linarith only [(abs_le.mp hη).2]
    exact (hC.trans (mul_le_mul_of_nonneg_left h (mul_nonneg hs hv))).trans
      (mul_le_mul_of_nonneg_right (mul_le_of_le_one_left hv hs') (by norm_num))
  have hy (a b : ℝ) : (a - b) ^ 2 ≤ 5 * a ^ 2 + 5 / 4 * b ^ 2 := by
    linarith only [sq_nonneg (4 * a + b)]
  have ht := sum_le_sum (s := univ) fun i _ =>
    hy (M i / (84 * σ)) (Real.sqrt 6 * (C i - (∑ j, C j) / 6) / 23.36)
  refine ht.trans ?_
  simp only [σ, sum_add_distrib, div_pow, mul_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 6),
    Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 32 / 2079), ← mul_sum, ← sum_div]
  rw [show (84 : ℝ) ^ 2 * (32 / 2079) = 3584 / 33 by norm_num, div_div_eq_mul_div,
    show (23.36 : ℝ) ^ 2 = 341056 / 625 by norm_num, div_div_eq_mul_div]
  linarith only [hM, hc, hv]

end HarmonicMap
