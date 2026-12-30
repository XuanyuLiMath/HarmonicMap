module

public import HarmonicMap.SixSphere.SelfOddContract
public import HarmonicMap.SixSphere.SelfOddInsert
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Removing the trace from the strong cubic

III.3B.1, `main.tex` lines 12163–12193. The trace of the symmetric
insertion in six dimensions is eight times the inserted vector.
Removing that trace leaves a mixed contraction in each fixed slice.
-/

open Finset
open scoped RealInnerProductSpace

public section

namespace HarmonicMap

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- The trace-free strong cubic and the squared norm of each original slice. -/
theorem self_odd_sym_trace (A : Fin 6 → Fin 6 → Fin 6 → E)
    (hs : ∀ i j k, A i j k = A j i k) (ht : ∀ i j k, A i j k = A i k j)
    (z : Fin 6 → E) (htr : ∀ i, (∑ j, A i j j) + z i = 0) :
    let K := fun i j k : Fin 6 =>
      (if i = j then z k else 0) + (if i = k then z j else 0) +
        (if j = k then z i else 0)
    let B := fun i j k => A i j k + (8 : ℝ)⁻¹ • K i j k
    (∀ i j k, B i j k = B j i k) ∧ (∀ i j k, B i j k = B i k j) ∧
      (∀ i, ∑ j, B i j j = 0) ∧
      ∀ i, (∑ j, ∑ k, ‖A i j k‖ ^ 2) =
        (∑ j, ∑ k, ‖B i j k‖ ^ 2) - (∑ k, ⟪B i i k, z k⟫) / 2 +
        (2 * (∑ j, ‖z j‖ ^ 2) + 12 * ‖z i‖ ^ 2) / 64 := by
  intro K B
  have h₁ (i j k) : B i j k = B j i k := by
    unfold B K
    simp only [show j = i ↔ i = j from eq_comm, hs i j k, add_assoc]
    rw [add_comm (if i = k then z j else 0)]
  have h₂ (i j k) : B i j k = B i k j := by
    unfold B K
    simp only [show k = j ↔ j = k from eq_comm, ht i j k]
    rw [add_comm (if i = j then z k else 0)]
  have hk : (∀ i, (∑ j, K i j j) = (8 : ℝ) • z i) ∧
      ∀ i, (∑ j, ∑ k, ‖K i j k‖ ^ 2) = 2 * (∑ j, ‖z j‖ ^ 2) + 12 * ‖z i‖ ^ 2 := by
    simpa [K, show (2 : ℝ) + 6 = 8 by norm_num, show (6 : ℝ) + 6 = 12 by norm_num]
      using self_odd_insert z (fun _ => 1)
  have h₃ (i) : ∑ j, B i j j = 0 := by
    unfold B
    rw [sum_add_distrib, ← smul_sum, hk.1, inv_smul_smul₀ (by norm_num : (8 : ℝ) ≠ 0)]
    exact htr i
  refine ⟨h₁, h₂, h₃, fun i => ?_⟩
  have hc : (∑ j, ∑ k, ⟪B i j k, K i j k⟫) = 2 * ∑ k, ⟪B i i k, z k⟫ := by
    simpa only [K, one_smul, one_mul, mul_one, ← sum_inner, h₃, inner_zero_left, add_zero]
      using (self_odd_contract B h₁ h₂ z (fun _ => 1)).2 i
  have he (j k) : ‖A i j k‖ ^ 2 = ‖B i j k‖ ^ 2 -
      (1 / 4) * ⟪B i j k, K i j k⟫ + (1 / 64) * ‖K i j k‖ ^ 2 := by
    have ha : A i j k = B i j k - (8 : ℝ)⁻¹ • K i j k := by
      unfold B
      rw [add_sub_cancel_right]
    rw [ha, norm_sub_sq_real, real_inner_smul_right, norm_smul, Real.norm_eq_abs,
      mul_pow, sq_abs]
    ring
  simp only [he, sum_add_distrib, sum_sub_distrib, ← mul_sum, hc, hk.2]
  ring

end HarmonicMap
