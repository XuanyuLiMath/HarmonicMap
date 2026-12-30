module

public import Mathlib.Analysis.InnerProductSpace.Basic
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Symmetrization of the quadratic to fourth-degree pairing

In III.1.18, (SN3), the four source indices give six choices of the
first pair. The four partial swaps have equal pairings against a tensor
symmetric in each pair. Against a fully symmetric tensor all six agree.
-/

open Finset
open scoped RealInnerProductSpace

public section

namespace HarmonicMap

variable {ι E : Type*} [Fintype ι] [NormedAddCommGroup E] [InnerProductSpace ℝ E]

private theorem rotation_sym_pair (Q R G : ι → ι → ι → ι → E)
    (hR : ∀ a b c d, R a b c d = Q a b c d + Q a c b d + Q a d b c +
      Q b c a d + Q b d a c + Q c d a b)
    (hG₁ : ∀ a b c d, G a b c d = G b a c d)
    (hG₃ : ∀ a b c d, G a b c d = G a b d c) :
    let B := fun X : ι → ι → ι → ι → E => ∑ a, ∑ b, ∑ c, ∑ d, ⟪X a b c d, G a b c d⟫
    let C := fun a b c d => Q a c b d
    let D := fun a b c d => Q c d a b
    B R = B Q + 4 * B C + B D ∧
      ((∀ a b c d, G a b c d = G a c b d) → B R = 6 * B Q) := by
  intro B C D
  have s₁ (X : ι → ι → ι → ι → E) : B (fun a b c d => X b a c d) = B X := by
    unfold B
    rw [sum_comm]
    refine sum_congr rfl fun a _ => sum_congr rfl fun b _ =>
      sum_congr rfl fun c _ => sum_congr rfl fun d _ => ?_
    rw [hG₁ b a c d]
  have s₃ (X : ι → ι → ι → ι → E) : B (fun a b c d => X a b d c) = B X := by
    unfold B
    refine sum_congr rfl fun a _ => sum_congr rfl fun b _ => ?_
    rw [sum_comm]
    refine sum_congr rfl fun c _ => sum_congr rfl fun d _ => ?_
    rw [hG₃ a b d c]
  have h₁ : B (fun a b c d => Q b c a d) = B C := s₁ C
  have h₃ : B (fun a b c d => Q a d b c) = B C := s₃ C
  have h₁₃ : B (fun a b c d => Q b d a c) = B C :=
    (s₁ (fun a b c d => Q a d b c)).trans h₃
  have he : B R = B Q + 4 * B C + B D := by
    have h : B R = B Q + B C + B (fun a b c d => Q a d b c) +
        B (fun a b c d => Q b c a d) + B (fun a b c d => Q b d a c) + B D := by
      simp only [B, C, D, hR, inner_add_left, sum_add_distrib]
    rw [h, h₃, h₁, h₁₃]
    ring
  refine ⟨he, fun hG₂ => ?_⟩
  have s₂ (X : ι → ι → ι → ι → E) : B (fun a b c d => X a c b d) = B X := by
    unfold B
    refine sum_congr rfl fun a _ => ?_
    rw [sum_comm]
    refine sum_congr rfl fun b _ => sum_congr rfl fun c _ => sum_congr rfl fun d _ => ?_
    rw [hG₂ a c b d]
  have hd : B D = B C := (s₂ (fun a b c d => Q b d a c)).trans h₁₃
  have hc : B C = B Q := s₂ Q
  rw [he, hd, hc]
  ring

private theorem rotation_sym_cauchy (R G : ι → ι → ι → ι → E) :
    (∑ a, ∑ b, ∑ c, ∑ d, ⟪R a b c d, G a b c d⟫) ^ 2 ≤
      (∑ a, ∑ b, ∑ c, ∑ d, ‖R a b c d‖ ^ 2) * ∑ a, ∑ b, ∑ c, ∑ d, ‖G a b c d‖ ^ 2 := by
  let X := fun i : ι × ι × ι × ι => R i.1 i.2.1 i.2.2.1 i.2.2.2
  let Y := fun i : ι × ι × ι × ι => G i.1 i.2.1 i.2.2.1 i.2.2.2
  have h := sum_sq_le_sum_mul_sum_of_sq_le_mul univ (r := fun i => ⟪X i, Y i⟫)
    (fun i _ => sq_nonneg ‖X i‖) (fun i _ => sq_nonneg ‖Y i‖) (fun i _ => by
      rw [sq, ← real_inner_self_eq_norm_sq, ← real_inner_self_eq_norm_sq]
      exact real_inner_mul_inner_self_le _ _)
  simpa only [Fintype.sum_prod_type, X, Y] using h

/-- **III.1.18, (SN3).** Cauchy–Schwarz after symmetrizing the four source
indices. The sum of the identity, four partial swaps and the double swap is
six times the squared norm of the symmetrized array. -/
theorem self_rotation_sym (Q G : ι → ι → ι → ι → E)
    (hQ₁ : ∀ a b c d, Q a b c d = Q b a c d)
    (hQ₂ : ∀ a b c d, Q a b c d = Q a b d c)
    (hG₁ : ∀ a b c d, G a b c d = G b a c d)
    (hG₂ : ∀ a b c d, G a b c d = G a c b d)
    (hG₃ : ∀ a b c d, G a b c d = G a b d c) :
    let S := ∑ a, ∑ b, ∑ c, ∑ d, (‖Q a b c d‖ ^ 2 +
      4 * ⟪Q a b c d, Q a c b d⟫ + ⟪Q a b c d, Q c d a b⟫)
    0 ≤ S ∧ (∑ a, ∑ b, ∑ c, ∑ d, ⟪Q a b c d, G a b c d⟫) ^ 2 ≤
      S / 6 * ∑ a, ∑ b, ∑ c, ∑ d, ‖G a b c d‖ ^ 2 := by
  intro S
  let R := fun a b c d => Q a b c d + Q a c b d + Q a d b c +
    Q b c a d + Q b d a c + Q c d a b
  have hR₁ (a b c d) : R a b c d = R b a c d := by
    unfold R
    rw [hQ₁ b a c d, hQ₂ c d b a]
    ac_rfl
  have hR₂ (a b c d) : R a b c d = R a c b d := by
    unfold R
    rw [hQ₂ a d c b, hQ₁ c b a d]
    ac_rfl
  have hR₃ (a b c d) : R a b c d = R a b d c := by
    unfold R
    rw [hQ₂ a b d c, hQ₁ d c a b]
    ac_rfl
  have hQR : (∑ a, ∑ b, ∑ c, ∑ d, ⟪Q a b c d, R a b c d⟫) = S := by
    simpa only [S, sum_add_distrib, ← mul_sum, real_inner_self_eq_norm_sq, real_inner_comm]
      using (rotation_sym_pair Q R Q (fun _ _ _ _ => rfl) hQ₁ hQ₂).1
  have hRR : (∑ a, ∑ b, ∑ c, ∑ d, ‖R a b c d‖ ^ 2) = 6 * S := by
    rw [← hQR]
    simpa only [real_inner_self_eq_norm_sq] using
      (rotation_sym_pair Q R R (fun _ _ _ _ => rfl) hR₁ hR₃).2 hR₂
  have hRG : (∑ a, ∑ b, ∑ c, ∑ d, ⟪R a b c d, G a b c d⟫) =
      6 * ∑ a, ∑ b, ∑ c, ∑ d, ⟪Q a b c d, G a b c d⟫ :=
    (rotation_sym_pair Q R G (fun _ _ _ _ => rfl) hG₁ hG₃).2 hG₂
  constructor
  · have h : 0 ≤ ∑ a, ∑ b, ∑ c, ∑ d, ‖R a b c d‖ ^ 2 :=
      sum_nonneg fun _ _ => sum_nonneg fun _ _ => sum_nonneg fun _ _ =>
        sum_nonneg fun _ _ => sq_nonneg _
    linarith only [hRR, h]
  · have h := rotation_sym_cauchy R G
    rw [hRR, hRG] at h
    linarith only [h]

end HarmonicMap
