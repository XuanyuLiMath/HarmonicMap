module

public import Mathlib.Basic.Real.Basic
public import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.BigOperators.Field
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Completing the six by six cubic square

III.3E.3, `main.tex` lines 13223–13280. The diagonal displacement
is measured in the orthonormal coefficient basis. Its cost is
the full squared diagonal norm divided by 46.72.
-/

open Finset

public section

namespace HarmonicMap

/-- Complete the diagonal translation while keeping every off-diagonal entry. -/
theorem self_moment_four_square (T : Fin 6 → Fin 6 → ℝ) (C : Fin 6 → ℝ) :
    11.68 * (∑ i, ∑ j, (T i j + (if i = j then C i / 23.36 else 0)) ^ 2) =
      11.68 * (∑ i, ∑ j, T i j ^ 2) + (∑ i, C i * T i i) + (∑ i, C i ^ 2) / 46.72 := by
  rw [mul_sum, mul_sum, sum_div, ← sum_add_distrib, ← sum_add_distrib]
  refine sum_congr rfl fun i _ => ?_
  rw [← add_sum_erase univ _ (mem_univ i), ← add_sum_erase univ (fun j => T i j ^ 2)
    (mem_univ i), ite_eq_left rfl]
  have h : (∑ j ∈ univ.erase i, (T i j + (if i = j then C i / 23.36 else 0)) ^ 2) =
      ∑ j ∈ univ.erase i, T i j ^ 2 := by
    refine sum_congr rfl fun j hj => ?_
    rw [ite_eq_right (mem_erase.mp hj).1.symm, add_zero]
  rw [h, show (11.68 : ℝ) = 292 / 25 by norm_num, show (23.36 : ℝ) = 584 / 25 by norm_num,
    show (46.72 : ℝ) = 1168 / 25 by norm_num]
  ring

/-- Split the cost into trace and trace-free parts in the units of (FI3). -/
theorem self_moment_four_trace (C : Fin 6 → ℝ) :
    (∑ i, C i ^ 2) = (∑ i, C i) ^ 2 / 6 + ∑ i, (C i - (∑ j, C j) / 6) ^ 2 := by
  simp only [sub_sq, sum_add_distrib, sum_sub_distrib, ← sum_mul, ← mul_sum, sum_const,
    card_univ, Fintype.card_fin, nsmul_eq_mul, Nat.cast_ofNat]
  ring

end HarmonicMap
