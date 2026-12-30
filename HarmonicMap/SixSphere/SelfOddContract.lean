module

public import Mathlib.Analysis.InnerProductSpace.Basic
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic.Ring

/-!
# Contraction against a symmetric three-index tensor

III.3B.1, `main.tex` lines 12163–12193. For a fixed first index two
of the three pairings agree. After summing over that index all three
give the same weighted trace.
-/

open Finset
open scoped RealInnerProductSpace

public section

namespace HarmonicMap

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- The full contraction and each first-index slice for the strong cubic. -/
theorem self_odd_contract (B : Fin 6 → Fin 6 → Fin 6 → E)
    (hs : ∀ i j k, B i j k = B j i k) (ht : ∀ i j k, B i j k = B i k j)
    (z : Fin 6 → E) (δ : Fin 6 → ℝ) :
    let K := fun i j k : Fin 6 =>
      (if i = j then δ i • z k else 0) + (if i = k then δ i • z j else 0) +
        (if j = k then δ j • z i else 0)
    (∑ i, ∑ j, ∑ k, ⟪B i j k, K i j k⟫) = 3 * (∑ i, ∑ k, δ i * ⟪B i i k, z k⟫) ∧
      ∀ i, (∑ j, ∑ k, ⟪B i j k, K i j k⟫) =
        2 * δ i * (∑ k, ⟪B i i k, z k⟫) + ∑ j, δ j * ⟪B i j j, z i⟫ := by
  intro K
  have he (i j k) : ⟪B i j k, K i j k⟫ =
      (if i = j then δ i * ⟪B i j k, z k⟫ else 0) +
      (if i = k then δ i * ⟪B i j k, z j⟫ else 0) +
      (if j = k then δ j * ⟪B i j k, z i⟫ else 0) := by
    unfold K
    split_ifs <;> simp only [inner_add_right, real_inner_smul_right, inner_zero_right]
  have hrow (i) : (∑ j, ∑ k, ⟪B i j k, K i j k⟫) =
      2 * δ i * (∑ k, ⟪B i i k, z k⟫) + ∑ j, δ j * ⟪B i j j, z i⟫ := by
    simp only [he, sum_add_distrib, sum_ite_eq, mem_univ, ite_true]
    rw [sum_comm]
    simp only [sum_ite_eq, mem_univ, ite_true, ht i _ i, ← mul_sum]
    ring
  refine ⟨?_, hrow⟩
  have hc : (∑ i, ∑ j, δ j * ⟪B i j j, z i⟫) = ∑ j, ∑ i, δ j * ⟪B j j i, z i⟫ := by
    rw [sum_comm]
    refine sum_congr rfl fun j _ => sum_congr rfl fun i _ => ?_
    rw [hs i j j, ht j i j]
  simp only [hrow, sum_add_distrib, hc, mul_assoc, ← mul_sum]
  ring

end HarmonicMap
