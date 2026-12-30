module

public import HarmonicMap.SixSphere.SelfEvenCommEdges
import Mathlib.Algebra.Order.Chebyshev

/-!
# The two trace contributions to the skew pairing

III.3C.4, `main.tex` lines 12764–12793. Each skew trace uses the
designated off-diagonal row in each input. Symmetry charges each
squared entry only once out of its two occurrences in the full norm.
-/

open Finset

public section

namespace HarmonicMap

/-- The squared skew trace costs at most 21 times the spread times the off-diagonal mass. -/
theorem self_even_trace_spread {δ : Fin 6 → ℝ} {v : ℝ} (hv : 0 ≤ v)
    (hw : ∀ i, ∑ j, (δ i - δ j) ^ 2 ≤ 42 * v)
    (F : Fin 7 → Fin 6 → Fin 6 → ℝ) (hs : ∀ r i j, F r i j = F r j i) :
    (∑ i, selfEvenTraceRow δ F i ^ 2) ≤ 21 * v * selfEvenOffSq F := by
  let B := fun i j : Fin 6 => if i = j then 0 else F j.castSucc j i
  have ht (i) : selfEvenTraceRow δ F i = ∑ j, (δ i - δ j) * B i j := by
    refine sum_congr rfl fun j _ => ?_
    by_cases h : i = j
    · rw [h, sub_self, zero_mul, zero_mul]
    simp only [B, ite_eq_right h, hs j.castSucc i j]
  have he (j : Fin 6) : (∑ i, B i j ^ 2) = ∑ i ∈ univ.erase j, F j.castSucc j i ^ 2 := by
    rw [← add_sum_erase univ _ (mem_univ j)]
    simp only [B, ite_true, zero_pow (by decide : 2 ≠ 0), zero_add]
    exact sum_congr rfl fun i hi => by rw [ite_eq_right (mem_erase.mp hi).1]
  have h (i) : selfEvenTraceRow δ F i ^ 2 ≤ 42 * v * ∑ j, B i j ^ 2 := by
    rw [ht]
    exact (sum_mul_sq_le_sq_mul_sq univ (fun j => δ i - δ j) (B i)).trans
      (mul_le_mul_of_nonneg_right (hw i) (sum_nonneg fun _ _ => sq_nonneg _))
  refine le_trans (sum_le_sum fun i _ => h i) ?_
  rw [← mul_sum, sum_comm]
  simp only [he]
  linarith only [mul_le_mul_of_nonneg_left (self_even_comm_edges F hs) hv]

private theorem even_trace_cs (x y : Fin 6 → ℝ) {A B : ℝ}
    (hx : (∑ i, x i ^ 2) ≤ A) (hy : (∑ i, y i ^ 2) ≤ B) :
    |∑ i, x i * y i| ^ 2 ≤ A * B := by
  rw [sq_abs]
  exact (sum_mul_sq_le_sq_mul_sq univ x y).trans
    (mul_le_mul hx hy (sum_nonneg fun _ _ => sq_nonneg _)
      (le_trans (sum_nonneg fun _ _ => sq_nonneg _) hx))

/-- The factors of the zonal term and the diagonal term before inserting d and q. -/
theorem self_even_trace_estimate {δ : Fin 6 → ℝ} {m : ℝ} (hm : 0 ≤ m)
    (h₂ : ∑ i, δ i ^ 2 = 7 * m ^ 2)
    (hw : ∀ i, ∑ j, (δ i - δ j) ^ 2 ≤ 42 * m ^ 2)
    (F : Fin 7 → Fin 6 → Fin 6 → ℝ) (hs : ∀ r i j, F r i j = F r j i)
    (a : Fin 7 → ℝ) :
    let P := Real.sqrt (∑ r, 42 * a r ^ 2)
    let D := Real.sqrt (selfEvenDiagSq F)
    let O := Real.sqrt (selfEvenOffSq F)
    let s := fun i => ∑ k, δ k * F i k k
    let U := selfEvenTraceRow δ F
    |∑ i : Fin 6, 7 * a i.castSucc * U i| ≤ Real.sqrt (7 / 6) * P * Real.sqrt 21 * m * O ∧
    |∑ i : Fin 6, s i.castSucc * U i| ≤ Real.sqrt 147 * m ^ 2 * D * O := by
  intro P D O s U
  have hD : 0 ≤ selfEvenDiagSq F := sum_nonneg fun _ _ => sum_nonneg fun _ _ => sq_nonneg _
  have hO : 0 ≤ selfEvenOffSq F :=
    sum_nonneg fun _ _ => sum_nonneg fun _ _ => sum_nonneg fun _ _ => sq_nonneg _
  have hU := self_even_trace_spread (sq_nonneg m) hw F hs
  constructor
  · have hp : (∑ i : Fin 6, (7 * a i.castSucc) ^ 2) ≤
        7 / 6 * ∑ r, 42 * a r ^ 2 := by
      rw [Fin.sum_univ_castSucc (n := 6), mul_add]
      refine le_add_of_le_of_nonneg ?_ (by positivity)
      rw [mul_sum]
      exact sum_le_sum fun i _ => le_of_eq (by ring)
    unfold P O
    apply le_of_sq_le_sq _ (by positivity)
    refine (even_trace_cs _ _ hp hU).trans_eq ?_
    simp only [mul_pow, Real.sq_sqrt hO, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 7 / 6),
      Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 21),
      Real.sq_sqrt (by positivity : 0 ≤ ∑ r, 42 * a r ^ 2)]
    ring
  · have he (r) : s r ^ 2 ≤ 7 * m ^ 2 * ∑ k, F r k k ^ 2 := by
      rw [← h₂]
      exact sum_mul_sq_le_sq_mul_sq univ δ (fun k => F r k k)
    have hd : (∑ i : Fin 6, s i.castSucc ^ 2) ≤ 7 * m ^ 2 * selfEvenDiagSq F := by
      unfold selfEvenDiagSq
      rw [Fin.sum_univ_castSucc (n := 6), mul_add, mul_sum]
      exact le_add_of_le_of_nonneg (sum_le_sum fun i _ => he _) (by positivity)
    unfold D O
    apply le_of_sq_le_sq _ (by positivity)
    refine (even_trace_cs _ _ hd hU).trans_eq ?_
    simp only [mul_pow, Real.sq_sqrt hO, Real.sq_sqrt hD,
      Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 147)]
    ring

end HarmonicMap
