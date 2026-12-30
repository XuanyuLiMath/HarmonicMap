module

public import HarmonicMap.SixSphere.SelfEvenStrongSpread
public import Mathlib.Analysis.Real.Sqrt
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

/-!
# Product of a skew coordinate matrix with the strong quadratic

III.3C.4, `main.tex` lines 12717–12763. The contracted diagonal
and the weighted rows have disjoint support. Their squared costs
are bounded by 42 and 14 times the spread, respectively.
-/

open Finset

public section

namespace HarmonicMap

local notation "𝔽" => Fin 7 → Fin 6 → Fin 6 → ℝ

private theorem strong_product_rows (δ : Fin 6 → ℝ) (F : 𝔽)
    (P : Fin 6 → Fin 6 → Fin 6 → ℝ → ℝ) (hp : ∀ i k, P i i k 0 = 0) :
    let A := fun (i k : Fin 6) => ∑ l : Fin 6, (δ i - δ l) * F l.castSucc l k
    let C := fun (i j k : Fin 6) => (δ i - δ j) * F j.castSucc i k
    (∑ i, ∑ j, ∑ k, P i j k (if j = i then A i k else C i j k)) =
      (∑ i, ∑ k, P i i k (A i k)) + ∑ i, ∑ j, ∑ k, P i j k (C i j k) := by
  intro A C
  rw [← sum_add_distrib]
  refine sum_congr rfl fun i _ => ?_
  have he (j) : (∑ k, P i j k (if j = i then A i k else C i j k)) =
      (if j = i then ∑ k, P i i k (A i k) else 0) + ∑ k, P i j k (C i j k) := by
    by_cases h : j = i
    · subst j
      simp [C, hp]
    · simp [h]
  simp only [he, sum_add_distrib, sum_ite_eq', mem_univ, ite_true]

private theorem strong_product_restrict (F : 𝔽) :
    (∑ i : Fin 6, ∑ j, ∑ k, F i.castSucc j k ^ 2) ≤ ∑ r, ∑ j, ∑ k, F r j k ^ 2 := by
  rw [Fin.sum_univ_castSucc (n := 6)]
  exact le_add_of_nonneg_right (sum_nonneg fun _ _ => sum_nonneg fun _ _ => sq_nonneg _)

/-- Squared mass of twice the strong matrix product in the skew square. -/
theorem self_even_strong_product {δ : Fin 6 → ℝ} {v : ℝ} (hv : 0 ≤ v)
    (hδ : ∑ i, δ i = 0) (h₂ : ∑ i, δ i ^ 2 = 7 * v)
    (hw : ∀ i j, (δ i - δ j) ^ 2 ≤ 14 * v) (F : 𝔽) :
    let R := fun (i j k : Fin 6) => if j = i then
      ∑ l : Fin 6, (δ i - δ l) * F l.castSucc l k else (δ i - δ j) * F j.castSucc i k
    (∑ i, ∑ j, ∑ k, R i j k ^ 2) ≤ 56 * v * ∑ r, ∑ j, ∑ k, F r j k ^ 2 := by
  intro R
  let M := ∑ i : Fin 6, ∑ j, ∑ k, F i.castSucc j k ^ 2
  have ha : (∑ i, ∑ k, (∑ j : Fin 6, (δ i - δ j) * F j.castSucc j k) ^ 2) ≤
      42 * v * M := by
    rw [sum_comm]
    have h := sum_le_sum (s := univ) fun k _ =>
      self_even_strong_spread hv hδ h₂ (fun j => F j.castSucc j k)
    rw [← mul_sum, sum_comm (f := fun k (j : Fin 6) => F j.castSucc j k ^ 2)] at h
    refine h.trans (mul_le_mul_of_nonneg_left ?_ (by positivity))
    exact sum_le_sum fun i _ => single_le_sum (f := fun j => ∑ k, F i.castSucc j k ^ 2)
      (fun _ _ => sum_nonneg fun _ _ => sq_nonneg _) (mem_univ i)
  have hc : (∑ i, ∑ j : Fin 6, ∑ k, ((δ i - δ j) * F j.castSucc i k) ^ 2) ≤
      14 * v * M := by
    rw [sum_comm]
    unfold M
    simp only [mul_sum, mul_pow]
    exact sum_le_sum fun j _ => sum_le_sum fun i _ => sum_le_sum fun k _ =>
      mul_le_mul_of_nonneg_right (hw i j) (sq_nonneg _)
  have he := strong_product_rows δ F (fun _ _ _ t => t ^ 2) (by simp)
  refine le_trans (le_of_eq he) ?_
  refine (add_le_add ha hc).trans ?_
  rw [← add_mul, show 42 * v + 14 * v = 56 * v by ring]
  exact mul_le_mul_of_nonneg_left (strong_product_restrict F) (by positivity)

/-- Cauchy–Schwarz pairing of the strong product with an arbitrary strong array. -/
theorem self_even_strong_product_cs {δ : Fin 6 → ℝ} {v : ℝ} (hv : 0 ≤ v)
    (hδ : ∑ i, δ i = 0) (h₂ : ∑ i, δ i ^ 2 = 7 * v)
    (hw : ∀ i j, (δ i - δ j) ^ 2 ≤ 14 * v) (F B : 𝔽) :
    |∑ i : Fin 6, ∑ j : Fin 6, (δ i - δ j) * ∑ k,
      (F j.castSucc j k * B i.castSucc i k + F j.castSucc i k * B i.castSucc j k)| ≤
      Real.sqrt (56 * v) * Real.sqrt (∑ r, ∑ j, ∑ k, F r j k ^ 2) *
        Real.sqrt (∑ r, ∑ j, ∑ k, B r j k ^ 2) := by
  let R := fun (i j k : Fin 6) => if j = i then
    ∑ l : Fin 6, (δ i - δ l) * F l.castSucc l k else (δ i - δ j) * F j.castSucc i k
  have he : (∑ i, ∑ j, ∑ k, R i j k * B i.castSucc j k) =
      ∑ i : Fin 6, ∑ j : Fin 6, (δ i - δ j) * ∑ k,
        (F j.castSucc j k * B i.castSucc i k + F j.castSucc i k * B i.castSucc j k) := by
    refine (strong_product_rows δ F (fun i j k t => t * B i.castSucc j k)
      (fun _ _ => zero_mul _)).trans ?_
    simp only [sum_mul, mul_sum, mul_add, sum_add_distrib, mul_assoc]
    refine congrArg (· + _) (sum_congr rfl fun i _ => ?_)
    rw [sum_comm]
  rw [← he]
  have hcs := sum_mul_sq_le_sq_mul_sq univ (fun p : Fin 6 × Fin 6 × Fin 6 => R p.1 p.2.1 p.2.2)
    (fun p => B p.1.castSucc p.2.1 p.2.2)
  simp only [Fintype.sum_prod_type] at hcs
  have hF : 0 ≤ ∑ r, ∑ j, ∑ k, F r j k ^ 2 :=
    sum_nonneg fun _ _ => sum_nonneg fun _ _ => sum_nonneg fun _ _ => sq_nonneg _
  have hB : 0 ≤ ∑ r, ∑ j, ∑ k, B r j k ^ 2 :=
    sum_nonneg fun _ _ => sum_nonneg fun _ _ => sum_nonneg fun _ _ => sq_nonneg _
  apply le_of_sq_le_sq _ (by positivity)
  rw [sq_abs, mul_pow, mul_pow, Real.sq_sqrt hF, Real.sq_sqrt hB, Real.sq_sqrt (by positivity)]
  exact hcs.trans (mul_le_mul (self_even_strong_product hv hδ h₂ hw F)
    (strong_product_restrict B)
    (sum_nonneg fun _ _ => sum_nonneg fun _ _ => sum_nonneg fun _ _ => sq_nonneg _)
    (by positivity))

end HarmonicMap
