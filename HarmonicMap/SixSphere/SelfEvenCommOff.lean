module

public import HarmonicMap.SixSphere.SelfEvenCommEdges
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Off-diagonal estimate for the strong commutator

III.3C.4, `main.tex` lines 12769–12806. The selected rows are
controlled by the fourth moment of the differences. For the other
rows Cauchy–Schwarz interchanges the two indices at equal cost.
Symmetry puts at most half the mass in the selected rows.
-/

open Finset

public section

namespace HarmonicMap

private theorem even_comm_selected (δ : Fin 6 → ℝ) (A : Fin 6 → Fin 6 → ℝ) :
    |∑ i, ∑ j, (δ i - δ j) ^ 2 * ∑ k, A i k * A j k| ≤
      Real.sqrt (∑ i, ∑ j, (δ i - δ j) ^ 4) * (∑ i, ∑ k, A i k ^ 2) := by
  have h₁ : (∑ i, ∑ j, (∑ k, A i k * A j k) ^ 2) ≤ (∑ i, ∑ k, A i k ^ 2) ^ 2 := by
    refine (sum_le_sum fun i _ => sum_le_sum fun j _ =>
      sum_mul_sq_le_sq_mul_sq univ (A i) (A j)).trans_eq ?_
    simp only [← mul_sum, ← sum_mul, sq]
  have hc := sum_mul_sq_le_sq_mul_sq univ (fun p : Fin 6 × Fin 6 => (δ p.1 - δ p.2) ^ 2)
    (fun p => ∑ k, A p.1 k * A p.2 k)
  have h4 (x : ℝ) : (x ^ 2) ^ 2 = x ^ 4 := by ring
  simp only [Fintype.sum_prod_type, h4] at hc
  have hn : 0 ≤ ∑ i, ∑ j, (δ i - δ j) ^ 4 := sum_nonneg fun _ _ =>
    sum_nonneg fun _ _ => by positivity
  apply le_of_sq_le_sq _ (mul_nonneg (Real.sqrt_nonneg _)
    (sum_nonneg fun _ _ => sum_nonneg fun _ _ => sq_nonneg _))
  rw [sq_abs, mul_pow, Real.sq_sqrt hn]
  exact hc.trans (mul_le_mul_of_nonneg_left h₁ hn)

private theorem even_comm_other (δ : Fin 6 → ℝ) {v : ℝ}
    (hw : ∀ i j, (δ i - δ j) ^ 2 ≤ 14 * v) (B : Fin 6 → Fin 6 → Fin 6 → ℝ) :
    |∑ i, ∑ j, (δ i - δ j) ^ 2 * ∑ k, B i j k * B j i k| ≤
      14 * v * (∑ i, ∑ j ∈ univ.erase i, ∑ k, B i j k ^ 2) := by
  have hc := sum_mul_sq_le_sq_mul_sq univ
    (fun p : Fin 6 × Fin 6 × Fin 6 => (δ p.1 - δ p.2.1) * B p.1 p.2.1 p.2.2)
    (fun p => (δ p.1 - δ p.2.1) * B p.2.1 p.1 p.2.2)
  have hp (x a b : ℝ) : x * a * (x * b) = x ^ 2 * (a * b) := by ring
  simp only [Fintype.sum_prod_type, hp, mul_pow, ← mul_sum] at hc
  have he : (∑ i, ∑ j, (δ i - δ j) ^ 2 * ∑ k, B j i k ^ 2) =
      ∑ i, ∑ j, (δ i - δ j) ^ 2 * ∑ k, B i j k ^ 2 := by
    rw [sum_comm]
    exact sum_congr rfl fun i _ => sum_congr rfl fun j _ => by rw [sub_sq_comm]
  rw [he, ← sq] at hc
  have hn : 0 ≤ ∑ i, ∑ j, (δ i - δ j) ^ 2 * ∑ k, B i j k ^ 2 :=
    sum_nonneg fun _ _ => sum_nonneg fun _ _ =>
      mul_nonneg (sq_nonneg _) (sum_nonneg fun _ _ => sq_nonneg _)
  refine (le_of_sq_le_sq ((sq_abs _).trans_le hc) hn).trans ?_
  rw [mul_sum]
  refine sum_le_sum fun i _ => ?_
  rw [← sum_erase_add univ (fun j => (δ i - δ j) ^ 2 * ∑ k, B i j k ^ 2) (mem_univ i),
    sub_self, zero_pow (by decide : 2 ≠ 0), zero_mul, add_zero, mul_sum]
  exact sum_le_sum fun j _ => mul_le_mul_of_nonneg_right (hw i j)
    (sum_nonneg fun _ _ => sq_nonneg _)

/-- The commutator on symmetric zero-diagonal inputs costs at most 20.41 times the spread. -/
theorem self_even_comm_off (δ : Fin 6 → ℝ) {v : ℝ} (hv : 0 ≤ v)
    (hw : ∀ i j, (δ i - δ j) ^ 2 ≤ 14 * v)
    (h4 : Real.sqrt (∑ i, ∑ j, (δ i - δ j) ^ 4) ≤ 26.82 * v)
    (F : Fin 7 → Fin 6 → Fin 6 → ℝ) (hs : ∀ r i j, F r i j = F r j i)
    (hz : ∀ r i, F r i i = 0) :
    |selfEvenComm δ F| ≤ 20.41 * v * selfEvenOffSq F := by
  obtain ⟨h₁, h₂⟩ := self_even_comm_edges_zero F hs hz
  have hx := (even_comm_selected δ (fun i => F i.castSucc i)).trans
    (mul_le_mul_of_nonneg_right h4 (sum_nonneg fun _ _ => sum_nonneg fun _ _ => sq_nonneg _))
  have hy := (even_comm_other δ hw (fun i => F i.castSucc)).trans
    (mul_le_mul_of_nonneg_left h₁ (by positivity))
  simp only [selfEvenComm, sum_sub_distrib, mul_sub]
  refine (abs_sub _ _).trans ((add_le_add hx hy).trans ?_)
  linarith only [mul_le_mul_of_nonneg_left h₂ hv]

end HarmonicMap
