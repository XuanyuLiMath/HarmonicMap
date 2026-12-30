module

public import Mathlib.Analysis.InnerProductSpace.Basic
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# The weighted row and mixed trace bounds

III.3B.1, `main.tex` lines 12163–12193. For the angular degrees zero
and two in (3B.1), bound the diagonal by the largest absolute weight
and the mixed pairing by the Euclidean norm of the weights.
-/

open Finset
open scoped RealInnerProductSpace

public section

namespace HarmonicMap

/-- The two estimates on the strong block after removal of its trace. -/
theorem self_odd_cross {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (B : Fin 6 → Fin 6 → E) (z : E) (δ : Fin 6 → ℝ) {m : ℝ}
    (hd : ∑ i, δ i ^ 2 = 7 * m ^ 2) (hm : 0 ≤ m)
    (hb : ∀ i, δ i ^ 2 ≤ 35 * m ^ 2 / 6) :
    let n := ∑ i, ∑ j, ‖B i j‖ ^ 2
    (-(2.416 * m) * n ≤ ∑ i, δ i * (∑ j, ‖B i j‖ ^ 2)) ∧
    (∑ i, δ i * ⟪B i i, z⟫) ^ 2 ≤ 7 * m ^ 2 * (n * ‖z‖ ^ 2) := by
  intro n
  constructor
  · unfold n
    rw [mul_sum]
    refine sum_le_sum fun i _ => mul_le_mul_of_nonneg_right ?_
      (sum_nonneg fun j _ => sq_nonneg _)
    have h : δ i ^ 2 ≤ (2.416 * m) ^ 2 := by linarith only [hb i, sq_nonneg m]
    exact (abs_le_of_sq_le_sq' h (by positivity)).1
  · refine (sum_mul_sq_le_sq_mul_sq univ δ (fun i => ⟪B i i, z⟫)).trans ?_
    rw [hd]
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    unfold n
    rw [sum_mul]
    refine sum_le_sum fun i _ => ?_
    have h : ‖B i i‖ ^ 2 ≤ ∑ j, ‖B i j‖ ^ 2 :=
      single_le_sum (f := fun j => ‖B i j‖ ^ 2) (fun _ _ => sq_nonneg _) (mem_univ i)
    refine le_trans ?_ (mul_le_mul_of_nonneg_right h (sq_nonneg ‖z‖))
    rw [← mul_pow, ← sq_abs]
    exact pow_le_pow_left₀ (abs_nonneg _) (abs_real_inner_le_norm _ _) 2

end HarmonicMap
