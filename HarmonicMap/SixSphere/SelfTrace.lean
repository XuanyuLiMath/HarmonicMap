module

public import Mathlib.Analysis.InnerProductSpace.Basic
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Tactic.Linarith

/-!
# Rayleigh bound for a symmetric trace-free quadratic coefficient

III.1.10, `main.tex` lines 6913–6941. If the least axis lies below
the threshold, weighted Cauchy–Schwarz controls its diagonal entry.
Symmetry pairs the other entries of the same row with the last column.
-/

open Finset

public section

namespace HarmonicMap

/-- A sufficient reciprocal-sum condition for a lower bound on the Rayleigh
quotient of a symmetric trace-free array. The zero array is allowed. -/
theorem self_trace_rayleigh {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {x : Fin 7 → ℝ} {τ : ℝ} (hx : Antitone x)
    (h : x 6 < τ → (∀ i ∈ (univ : Finset (Fin 7)).erase 6, τ < x i) ∧
      (τ - x 6) * (∑ i ∈ (univ : Finset (Fin 7)).erase 6, 1 / (x i - τ)) ≤ 1)
    (C : Fin 7 → Fin 7 → E) (hsymm : ∀ i j, C i j = C j i) (htr : ∑ i, C i i = 0) :
    τ * (∑ i, ∑ j, ‖C i j‖ ^ 2) ≤ ∑ i, x i * ∑ j, ‖C i j‖ ^ 2 := by
  rcases le_or_gt τ (x 6) with hτ | hτ
  · rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_right
      (hτ.trans (hx (Fin.le_last i))) (Finset.sum_nonneg fun j _ => sq_nonneg _)
  let s := (univ : Finset (Fin 7)).erase 6
  obtain ⟨hi, hsum⟩ := h hτ
  have hp := sub_pos.mpr hτ
  have hw : ∀ i ∈ s, 0 < x i - τ := fun i hi' => sub_pos.mpr (hi i hi')
  have hf : ∀ i ∈ s, 0 ≤ 1 / (x i - τ) := fun i hi' => (one_div_pos.mpr (hw i hi')).le
  have hpair (i : Fin 7) (hi' : i ∈ s) : τ - x 6 ≤ x i - τ := by
    have hle := (mul_le_mul_of_nonneg_left (single_le_sum hf hi') hp.le).trans hsum
    rwa [← mul_div_assoc, mul_one, div_le_one (hw i hi')] at hle
  have herase (f : Fin 7 → ℝ) : (∑ i ∈ s, f i) + f 6 = ∑ i, f i :=
    sum_erase_add univ f (mem_univ 6)
  have hdiag : (τ - x 6) * ‖C 6 6‖ ^ 2 ≤ ∑ i ∈ s, (x i - τ) * ‖C i i‖ ^ 2 := by
    have h0 : ∑ i ∈ s, C i i = -C 6 6 :=
      eq_neg_of_add_eq_zero_left ((sum_erase_add univ (fun i => C i i) (mem_univ 6)).trans htr)
    have hn : ‖C 6 6‖ ≤ ∑ i ∈ s, ‖C i i‖ := by
      rw [← norm_neg, ← h0]
      exact norm_sum_le _ _
    have hg : ∀ i ∈ s, 0 ≤ (x i - τ) * ‖C i i‖ ^ 2 :=
      fun i hi' => mul_nonneg (hw i hi').le (sq_nonneg _)
    have hcs := Finset.sum_sq_le_sum_mul_sum_of_sq_le_mul s
      (r := fun i => ‖C i i‖) hf hg (fun i hi' => by
        rw [← mul_assoc, div_mul_cancel₀ _ (hw i hi').ne', one_mul])
    refine (mul_le_mul_of_nonneg_left
      ((pow_le_pow_left₀ (norm_nonneg _) hn 2).trans hcs) hp.le).trans ?_
    rw [← mul_assoc]
    exact mul_le_of_le_one_left (sum_nonneg hg) hsum
  have hrow : (τ - x 6) * (∑ j, ‖C 6 j‖ ^ 2) ≤
      ∑ i ∈ s, (x i - τ) * ∑ j, ‖C i j‖ ^ 2 := by
    rw [← herase (fun j => ‖C 6 j‖ ^ 2), mul_add, Finset.mul_sum]
    refine (add_le_add le_rfl hdiag).trans ?_
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun i hi' => ?_
    rw [hsymm 6 i]
    have hsub := Finset.single_le_sum (s := s) (f := fun j => ‖C i j‖ ^ 2)
      (fun j _ => sq_nonneg _) hi'
    rw [← herase (fun j => ‖C i j‖ ^ 2), mul_add, add_comm]
    exact add_le_add (mul_le_mul_of_nonneg_left hsub (hw i hi').le)
      (mul_le_mul_of_nonneg_right (hpair i hi') (sq_nonneg _))
  simp only [sub_mul, Finset.sum_sub_distrib, ← Finset.mul_sum] at hrow
  rw [← herase (fun i => ∑ j, ‖C i j‖ ^ 2), ← herase (fun i => x i * ∑ j, ‖C i j‖ ^ 2)]
  linarith only [hrow]

end HarmonicMap
