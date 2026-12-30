module

public import HarmonicMap.SixSphere.SelfOddInsertCross
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# The mixed contraction in the angular-one and angular-three block

III.3B.1, `main.tex` lines 12163–12193. Since the strong cubic is
trace-free, its contraction is unchanged when we subtract the trace
from the insertion. Cauchy–Schwarz then uses the smaller squared norm.
-/

open Finset
open scoped RealInnerProductSpace

public section

namespace HarmonicMap

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

private theorem odd_tensor_cauchy (B U : Fin 6 → Fin 6 → Fin 6 → E) :
    (∑ i, ∑ j, ∑ k, ⟪B i j k, U i j k⟫) ^ 2 ≤
      (∑ i, ∑ j, ∑ k, ‖B i j k‖ ^ 2) * ∑ i, ∑ j, ∑ k, ‖U i j k‖ ^ 2 := by
  let X := fun p : Fin 6 × Fin 6 × Fin 6 => B p.1 p.2.1 p.2.2
  let Y := fun p : Fin 6 × Fin 6 × Fin 6 => U p.1 p.2.1 p.2.2
  have h := sum_sq_le_sum_mul_sum_of_sq_le_mul univ (r := fun p => ⟪X p, Y p⟫)
    (fun p _ => sq_nonneg ‖X p‖) (fun p _ => sq_nonneg ‖Y p‖) (fun p _ => by
      rw [sq, ← real_inner_self_eq_norm_sq, ← real_inner_self_eq_norm_sq]
      exact real_inner_mul_inner_self_le _ _)
  simpa only [Fintype.sum_prod_type, X, Y] using h

/-- The mixed tensor bound for the second matrix of (3B.1). -/
theorem self_odd_even_cross (B : Fin 6 → Fin 6 → Fin 6 → E)
    (hs : ∀ i j k, B i j k = B j i k) (ht : ∀ i j k, B i j k = B i k j)
    (htr : ∀ i, ∑ j, B i j j = 0) (z : Fin 6 → E) (δ : Fin 6 → ℝ)
    (hd : ∑ i, δ i = 0) {m : ℝ} (hδ : ∑ i, δ i ^ 2 = 7 * m ^ 2)
    (hb : ∀ i, δ i ^ 2 ≤ 35 * m ^ 2 / 6) :
    (∑ i, δ i * (∑ k, ⟪B i i k, z k⟫)) ^ 2 ≤
      (∑ i, ∑ j, ∑ k, ‖B i j k‖ ^ 2) * (5.25 * m ^ 2 * (∑ i, ‖z i‖ ^ 2)) := by
  let K := fun (d : Fin 6 → ℝ) (u : Fin 6 → E) (i j k : Fin 6) =>
    (if i = j then d i • u k else 0) + (if i = k then d i • u j else 0) +
      (if j = k then d j • u i else 0)
  let y := fun i => δ i • z i
  let U := fun i j k => (3 : ℝ)⁻¹ • K δ z i j k - (12 : ℝ)⁻¹ • K (fun _ => 1) y i j k
  have h₀ (k) : ∑ i, B i i k = 0 := by
    refine (sum_congr rfl fun i _ => ?_).trans (htr k)
    rw [ht i i k, hs i k i]
  have h₁ : (∑ i, ∑ j, ∑ k, ⟪B i j k, K (fun _ => 1) y i j k⟫) = 0 := by
    refine (self_odd_contract B hs ht y (fun _ => 1)).1.trans ?_
    rw [sum_comm]
    simp only [one_mul, ← sum_inner, h₀, inner_zero_left, sum_const_zero, mul_zero]
  have h₂ : (∑ i, ∑ j, ∑ k, ⟪B i j k, K δ z i j k⟫) =
      3 * ∑ i, δ i * (∑ k, ⟪B i i k, z k⟫) := by
    refine (self_odd_contract B hs ht z δ).1.trans ?_
    simp only [← mul_sum]
  have hpair : (∑ i, ∑ j, ∑ k, ⟪B i j k, U i j k⟫) =
      ∑ i, δ i * (∑ k, ⟪B i i k, z k⟫) := by
    simp only [U, inner_sub_right, real_inner_smul_right, sum_sub_distrib, ← mul_sum, h₁, h₂]
    ring
  rw [← hpair]
  refine (odd_tensor_cauchy B U).trans (mul_le_mul_of_nonneg_left ?_
    (sum_nonneg fun _ _ => sum_nonneg fun _ _ => sum_nonneg fun _ _ => sq_nonneg _))
  have hn : (∑ i, ∑ j, ∑ k, ‖U i j k‖ ^ 2) = (∑ i, δ i ^ 2) / 3 * (∑ i, ‖z i‖ ^ 2) +
      (∑ i, δ i ^ 2 * ‖z i‖ ^ 2) / 2 := self_odd_insert_cross z δ hd
  have hle : (∑ i, δ i ^ 2 * ‖z i‖ ^ 2) ≤ 35 * m ^ 2 / 6 * ∑ i, ‖z i‖ ^ 2 := by
    rw [mul_sum]
    exact sum_le_sum fun i _ => mul_le_mul_of_nonneg_right (hb i) (sq_nonneg _)
  rw [hn, hδ]
  linarith only [hle]

end HarmonicMap
