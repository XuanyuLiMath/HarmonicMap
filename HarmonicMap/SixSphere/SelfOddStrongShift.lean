module

public import Mathlib.Basic.Real.Basic
public import Mathlib.Algebra.Order.Chebyshev
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Shifting the strong angular-one cubic

III.3B.3, `main.tex` lines 12325–12370. Expand the shift with the original
diagonal weights, keeping the uniform lower bound for the shifted square.
-/

open Finset

public section

namespace HarmonicMap

/-- The angular-one quadratic, linear and constant terms in (RE12). -/
theorem self_odd_strong_shift (d c k : ℝ) (δ a b : Fin 6 → ℝ) (A : Fin 6 → Fin 6 → ℝ)
    (hd : ∀ i j, 11.68 ≤ d + 38 / 13 * δ j - 3.44 * δ i ^ 2) :
    let D := fun i => d + 38 / 13 * δ i - 3.44 * δ i ^ 2
    let T := fun i j => A i j - (if i = j then c * k * a i else 0)
    11.68 * (∑ i, ∑ j, T i j ^ 2) + (∑ i, 2 * c * (k * D i * a i - b i) * T i i) -
      c ^ 2 * (2 * k * (∑ i, a i * b i) - k ^ 2 * (∑ i, D i * a i ^ 2)) ≤
      (∑ i, ∑ j, (d + 38 / 13 * δ j - 3.44 * δ i ^ 2) * A i j ^ 2) -
        2 * ∑ i, c * b i * A i i := by
  intro D T
  let W := fun i j => d + 38 / 13 * δ j - 3.44 * δ i ^ 2
  let C := fun i => D i * (T i i ^ 2 - A i i ^ 2)
  have hrow (i) : 11.68 * (∑ j, T i j ^ 2) ≤ (∑ j, W i j * A i j ^ 2) + C i := by
    calc
      _ ≤ ∑ j, W i j * T i j ^ 2 := by
        rw [mul_sum]
        exact sum_le_sum fun j _ => mul_le_mul_of_nonneg_right (hd i j) (sq_nonneg _)
      _ = ∑ j, (W i j * A i j ^ 2 + if i = j then C i else 0) := by
        refine sum_congr rfl fun j _ => ?_
        by_cases hij : i = j
        · subst j
          rw [ite_eq_left rfl]
          change D i * T i i ^ 2 = D i * A i i ^ 2 + D i * (T i i ^ 2 - A i i ^ 2)
          ring
        · simp only [T, ite_eq_right hij, sub_zero, add_zero]
      _ = _ := by rw [sum_add_distrib, sum_ite_eq, ite_eq_left (mem_univ i)]
  rw [mul_sum, mul_sum (s := univ) (a := 2 * k), mul_sum (s := univ) (a := k ^ 2),
    ← sum_sub_distrib, mul_sum (s := univ) (a := c ^ 2), mul_sum (s := univ) (a := (2 : ℝ)),
    ← sum_add_distrib, ← sum_sub_distrib, ← sum_sub_distrib]
  refine sum_le_sum fun i _ => ?_
  refine (sub_le_sub (add_le_add (hrow i) le_rfl) le_rfl).trans (le_of_eq ?_)
  change (∑ j, W i j * A i j ^ 2) + C i + _ - _ =
    (∑ j, W i j * A i j ^ 2) - _
  simp only [C, T, ite_true]
  ring

end HarmonicMap
