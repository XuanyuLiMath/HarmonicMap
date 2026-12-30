module

public import Mathlib.Analysis.InnerProductSpace.Basic
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic.Ring

/-!
# Insertion of a diagonal weight into a cubic tensor

III.3B.1, `main.tex` lines 12163–12193. The three insertions in the
angular-one and angular-three block overlap only when all indices
coincide. There the three equal summands contribute nine times the
squared norm of one summand.
-/

open Finset

public section

namespace HarmonicMap

/-- Trace and squared row norms of the symmetric insertion in (3B.1). -/
theorem self_odd_insert {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (z : Fin 6 → E) (δ : Fin 6 → ℝ) :
    let K := fun i j k : Fin 6 => (if i = j then δ i • z k else 0) +
      (if i = k then δ i • z j else 0) + (if j = k then δ j • z i else 0)
    (∀ i, (∑ j, K i j j) = (2 * δ i + ∑ j, δ j) • z i) ∧
    ∀ i, (∑ j, ∑ k, ‖K i j k‖ ^ 2) =
      2 * δ i ^ 2 * (∑ j, ‖z j‖ ^ 2) + ((∑ j, δ j ^ 2) + 6 * δ i ^ 2) * ‖z i‖ ^ 2 := by
  intro K
  constructor
  · intro i
    simp only [K, ite_true, sum_add_distrib, sum_ite_eq, mem_univ, two_mul, add_smul, sum_smul]
  intro i
  have hrow (j) : (∑ k, ‖K i j k‖ ^ 2) = δ i ^ 2 * ‖z j‖ ^ 2 + δ j ^ 2 * ‖z i‖ ^ 2 +
      if i = j then δ i ^ 2 * (∑ k, ‖z k‖ ^ 2) + 6 * δ i ^ 2 * ‖z i‖ ^ 2 else 0 := by
    by_cases hij : i = j
    · subst j
      have he (k) : ‖K i i k‖ ^ 2 = δ i ^ 2 * ‖z k‖ ^ 2 +
          if i = k then 8 * δ i ^ 2 * ‖z i‖ ^ 2 else 0 := by
        by_cases hik : i = k
        · subst k
          simp only [K, ite_true, ← add_smul, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs]
          ring
        · simp [K, hik, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs]
      simp only [he, sum_add_distrib, ← mul_sum, sum_ite_eq, mem_univ, ite_true]
      ring
    · have he (k) : ‖K i j k‖ ^ 2 =
          (if i = k then δ i ^ 2 * ‖z j‖ ^ 2 else 0) +
          (if j = k then δ j ^ 2 * ‖z i‖ ^ 2 else 0) := by
        by_cases hik : i = k
        · subst k
          simp [K, hij, Ne.symm hij, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs]
        · by_cases hjk : j = k <;>
            simp [K, hij, hik, hjk, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs]
      simp only [he, sum_add_distrib, sum_ite_eq, mem_univ, ite_true, ite_eq_right hij, add_zero]
  simp only [hrow, sum_add_distrib, sum_ite_eq, mem_univ, ite_true, ← mul_sum, ← sum_mul]
  ring

end HarmonicMap
