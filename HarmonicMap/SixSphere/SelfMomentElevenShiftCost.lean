module

public import Mathlib.Analysis.Real.Sqrt
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Radial normalization of the degree-three shift

III.3E.6, `main.tex` lines 13543–13563. Bound the trace
and trace-free parts using their common radial coefficient.
-/

public section

namespace HarmonicMap

/-- The degree-two matrix normalization contributes the factor 1/√(63/2). -/
theorem self_moment_eleven_shift_cost {o J m T X Q a b : ℝ}
    (ho : |o| ≤ 0.107) (hm : 0 ≤ m) (hT : 0 ≤ T) (hX : 0 ≤ X)
    (hQ : 0 ≤ Q) (hJ : J ^ 2 ≤ 6 * 0.264 ^ 2 * m ^ 2)
    (ha : |a| ≤ 21 * Q) (hb : |b| ≤ (20 * T + 4.5 * X) * J * Q) :
    let c := (-2 / 99 * Real.sqrt (6237 / 16)) / Real.sqrt (63 / 2)
    |c * ((o * a + b) / Real.sqrt 6)| ≤
      (0.069 + 0.038 * m * (10 * T + 4.5 * X)) * Q := by
  intro c
  have hc : |c / Real.sqrt 6| ≤ 0.0291 := by
    apply le_of_sq_le_sq _ (by norm_num)
    unfold c
    rw [sq_abs, div_pow, div_pow, mul_pow,
      Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 6237 / 16),
      Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 63 / 2), Real.sq_sqrt (by norm_num)]
    norm_num
  have hj : J ≤ 0.65 * m := by
    apply le_of_sq_le_sq _ (by positivity)
    exact hJ.trans (by nlinarith only [sq_nonneg m])
  rw [show c * ((o * a + b) / Real.sqrt 6) =
      c / Real.sqrt 6 * (o * a + b) by ring, abs_mul]
  refine (mul_le_mul hc (abs_add_le _ _) (abs_nonneg _) (by norm_num)).trans ?_
  rw [abs_mul]
  have hb' := hb.trans (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left hj (by positivity : 0 ≤ 20 * T + 4.5 * X)) hQ)
  have ha' := mul_le_mul ho ha (abs_nonneg _) (by norm_num)
  refine (mul_le_mul_of_nonneg_left (add_le_add ha' hb') (by norm_num : (0 : ℝ) ≤ 0.0291)).trans ?_
  apply le_of_sub_nonneg
  ring_nf
  positivity

end HarmonicMap
