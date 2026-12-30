module

public import Mathlib.Analysis.Real.Sqrt
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Tactic.Choose
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Symmetric trace-free projection of the trace center

III.3E.6, `main.tex` lines 13539–13555. Project the tensor of each
coordinate vector with w onto the symmetric trace-free matrices.
The contraction is unchanged and the six squared norms add up to
10/3 times the squared norm of w.
-/

open Finset

public section

namespace HarmonicMap

private theorem moment_eleven_sym_row (w : Fin 6 → ℝ) (r : Fin 6) :
    ∃ P : Fin 6 → Fin 6 → ℝ,
      (∀ A : Fin 6 → Fin 6 → ℝ, (∀ i j, A i j = A j i) → (∑ i, A i i) = 0 →
        (∑ i, ∑ j, P i j * A i j) = ∑ i, w i * A i r) ∧
      (∑ i, ∑ j, P i j ^ 2) = 1 / 2 * (∑ i, w i ^ 2) + 1 / 3 * w r ^ 2 := by
  let P := fun i j => (if r = j then 1 / 2 * w i else 0) +
    (if r = i then 1 / 2 * w j else 0) - (if i = j then 1 / 6 * w r else 0)
  have hp (A : Fin 6 → Fin 6 → ℝ) (hs : ∀ i j, A i j = A j i) (ht : (∑ i, A i i) = 0) :
      (∑ i, ∑ j, P i j * A i j) = ∑ i, w i * A i r := by
    have h₂ : (∑ i, ∑ j, (if r = i then 1 / 2 * w j else 0) * A i j) =
        1 / 2 * ∑ i, w i * A i r := by
      rw [sum_comm]
      simp only [ite_mul, zero_mul, sum_ite_eq, mem_univ, ite_true, mul_sum]
      refine sum_congr rfl fun i _ => ?_
      rw [hs r i, mul_assoc]
    simp only [P, sub_mul, add_mul, sum_sub_distrib, sum_add_distrib, h₂]
    simp only [ite_mul, zero_mul, sum_ite_eq, mem_univ, ite_true, mul_assoc, ← mul_sum,
      ht, mul_zero]
    ring
  have hs (i j) : P i j = P j i := by
    by_cases hij : i = j
    · subst j
      rfl
    · simp only [P, ite_eq_right hij, ite_eq_right (Ne.symm hij), add_comm]
  have ht : (∑ i, P i i) = 0 := by
    simp only [P, ite_true, sum_sub_distrib, sum_add_distrib, sum_ite_eq, mem_univ,
      sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul, Nat.cast_ofNat]
    ring
  have hd (i) : w i * P i r = 1 / 2 * w i ^ 2 + (if r = i then 1 / 3 * w i ^ 2 else 0) := by
    by_cases hi : r = i
    · subst i
      simp only [P, ite_true]
      ring
    · simp only [P, ite_true, ite_eq_right hi, ite_eq_right (Ne.symm hi)]
      ring
  refine ⟨P, hp, ?_⟩
  have h := hp P hs ht
  simp only [← sq, hd, sum_add_distrib, ← mul_sum, sum_ite_eq, mem_univ, ite_true] at h
  exact h

/-- The symmetric trace-free contraction for the trace part of the angular-one center. -/
theorem self_moment_eleven_sym (E : Fin 6 → Fin 6 → Fin 6 → ℝ)
    (hs : ∀ r i j, E r i j = E r j i) (ht : ∀ r, (∑ i, E r i i) = 0) (w : Fin 6 → ℝ) :
    |∑ r, ∑ i, w i * E r i r| ≤ Real.sqrt (10 / 3) * Real.sqrt (∑ i, w i ^ 2) *
      Real.sqrt (∑ r, ∑ i, ∑ j, E r i j ^ 2) := by
  choose P hp hn using moment_eleven_sym_row w
  have he : (∑ r, ∑ i, ∑ j, P r i j * E r i j) = ∑ r, ∑ i, w i * E r i r :=
    sum_congr rfl fun r _ => hp r (E r) (hs r) (ht r)
  have hP : (∑ r, ∑ i, ∑ j, P r i j ^ 2) = 10 / 3 * ∑ i, w i ^ 2 := by
    simp only [hn, sum_add_distrib, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul,
      Nat.cast_ofNat, ← mul_sum]
    ring
  have hcs := sum_mul_sq_le_sq_mul_sq univ
    (fun p : Fin 6 × Fin 6 × Fin 6 => P p.1 p.2.1 p.2.2) (fun p => E p.1 p.2.1 p.2.2)
  simp only [Fintype.sum_prod_type, he, hP] at hcs
  have hw : 0 ≤ ∑ i, w i ^ 2 := sum_nonneg fun _ _ => sq_nonneg _
  have hE : 0 ≤ ∑ r, ∑ i, ∑ j, E r i j ^ 2 :=
    sum_nonneg fun _ _ => sum_nonneg fun _ _ => sum_nonneg fun _ _ => sq_nonneg _
  apply le_of_sq_le_sq _ (by positivity)
  rw [sq_abs, mul_pow, mul_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 10 / 3),
    Real.sq_sqrt hw, Real.sq_sqrt hE]
  exact hcs

end HarmonicMap
