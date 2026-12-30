module

public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Mixed scalar and skew pairing on angular-linear quadratics

III.3C.3, `main.tex` lines 12547–12580. Combining opposite orders
replaces the skew differences by their squares. Apply Cauchy–Schwarz
separately to the diagonal and off-diagonal entries of the input.
-/

open Finset

public section

namespace HarmonicMap

private theorem even_trace_cauchy (w X : Fin 6 → Fin 6 → ℝ) {M : ℝ} (hm : 0 ≤ M)
    (hx : (∑ i, ∑ j, X i j ^ 2) ≤ M ^ 2) :
    |∑ i, ∑ j, w i j ^ 2 * X i j| ≤ Real.sqrt (∑ i, ∑ j, w i j ^ 4) * M := by
  have hc := sum_mul_sq_le_sq_mul_sq univ (fun p : Fin 6 × Fin 6 => w p.1 p.2 ^ 2)
    (fun p => X p.1 p.2)
  have h4 (u : ℝ) : (u ^ 2) ^ 2 = u ^ 4 := by ring
  simp only [Fintype.sum_prod_type, h4] at hc
  have hn : 0 ≤ ∑ i, ∑ j, w i j ^ 4 :=
    sum_nonneg fun _ _ => sum_nonneg fun _ _ => by positivity
  apply le_of_sq_le_sq _ (mul_nonneg (Real.sqrt_nonneg _) hm)
  rw [sq_abs, mul_pow, Real.sq_sqrt hn]
  exact hc.trans (mul_le_mul_of_nonneg_left hx hn)

private theorem even_trace_off (B : Fin 6 → Fin 6 → ℝ) :
    (∑ i, ∑ j, (B j i * B i j) ^ 2) ≤ (∑ i, ∑ j, B i j ^ 2) ^ 2 := by
  let M := ∑ i, ∑ j, B i j ^ 2
  have hb (j i) : B j i ^ 2 ≤ M :=
    (single_le_sum (f := fun k => B j k ^ 2) (fun _ _ => sq_nonneg _) (mem_univ i)).trans
      (single_le_sum (f := fun k => ∑ l, B k l ^ 2)
        (fun _ _ => sum_nonneg fun _ _ => sq_nonneg _) (mem_univ j))
  calc
    _ ≤ ∑ i, ∑ j, M * B i j ^ 2 := by
      refine sum_le_sum fun i _ => sum_le_sum fun j _ => ?_
      rw [mul_pow]
      exact mul_le_mul_of_nonneg_right (hb j i) (sq_nonneg _)
    _ = _ := by simp only [← mul_sum, M, sq]

/-- The signed scalar-skew trace is bounded by the fourth spread times the input mass. -/
theorem self_even_skew_trace (δ : Fin 6 → ℝ) (A : Fin 6 → Fin 6 → ℝ) (c q : ℝ)
    (hq : 0 ≤ q) :
    let w := fun i j => δ i - δ j
    let D := fun i => c - q * δ i
    let L := ∑ i, ∑ j, w i j * (A j i * (D j * A i j) + A j j * (D i * A i i))
    |L| ≤ q / 2 * Real.sqrt (∑ i, ∑ j, w i j ^ 4) * (∑ i, ∑ j, A i j ^ 2) := by
  intro w D L
  let B := fun i j => if i = j then 0 else A i j
  let P := fun i j => w i j * (A j i * (D j * A i j) + A j j * (D i * A i i))
  let X := ∑ i, ∑ j, w i j ^ 2 * (B j i * B i j)
  let Y := ∑ i, ∑ j, w i j ^ 2 * (A j j * A i i)
  let Z := Real.sqrt (∑ i, ∑ j, w i j ^ 4)
  have hp (i j) : P i j + P j i =
      q * (w i j ^ 2 * (B j i * B i j) - w i j ^ 2 * (A j j * A i i)) := by
    by_cases h : i = j
    · subst j
      simp [P, w]
    · simp only [P, w, D, B, ite_eq_right h, ite_eq_right (Ne.symm h)]
      ring
  have he : L = q / 2 * (X - Y) := by
    have hsum : (∑ i, ∑ j, (P i j + P j i)) = q * (X - Y) := by
      simp only [hp, X, Y, sum_sub_distrib, ← mul_sum]
    simp only [sum_add_distrib] at hsum
    rw [sum_comm (f := fun i j => P j i)] at hsum
    change (∑ i, ∑ j, P i j) = _
    linarith only [hsum]
  have hm : (∑ i, ∑ j, B i j ^ 2) + (∑ i, A i i ^ 2) = ∑ i, ∑ j, A i j ^ 2 := by
    rw [← sum_add_distrib]
    refine sum_congr rfl fun i _ => ?_
    rw [← sum_erase_add univ (fun j => B i j ^ 2) (mem_univ i),
      ← sum_erase_add univ (fun j => A i j ^ 2) (mem_univ i)]
    rw [show B i i = 0 by simp [B], zero_pow (by decide), add_zero]
    refine congrArg (· + A i i ^ 2) (sum_congr rfl fun j hj => ?_)
    rw [show B i j = A i j from ite_eq_right (mem_erase.mp hj).1.symm]
  have hx : |X| ≤ Z * (∑ i, ∑ j, B i j ^ 2) :=
    even_trace_cauchy w (fun i j => B j i * B i j)
      (sum_nonneg fun _ _ => sum_nonneg fun _ _ => sq_nonneg _) (even_trace_off B)
  have hy : |Y| ≤ Z * (∑ i, A i i ^ 2) := by
    refine even_trace_cauchy w (fun i j => A j j * A i i) (sum_nonneg fun _ _ => sq_nonneg _) ?_
    simp only [mul_pow, ← sum_mul, ← mul_sum]
    exact le_of_eq (sq _).symm
  have hq' : 0 ≤ q / 2 := by positivity
  rw [he, abs_mul, abs_of_nonneg hq', mul_assoc, ← hm, mul_add]
  exact mul_le_mul_of_nonneg_left ((abs_sub _ _).trans (add_le_add hx hy)) hq'

end HarmonicMap
