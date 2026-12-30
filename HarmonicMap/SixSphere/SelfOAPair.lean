module

public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# The component parallel to the symmetric mean

III.7D.3 of `main.tex`. Use the residual estimate of (FI3)
before dividing by the squared length of the diagonal.
-/

open Finset

public section

namespace HarmonicMap

/-- The parallel coefficient in (FI24), including the zero diagonal case. -/
theorem self_oa_pair (C S : Fin 6 → ℝ) {k p : ℝ} (hp : 0 ≤ p) (hp' : p ≤ 1)
    (hk : 8.4 < k) (hk' : k < 9) (hs : (∑ i, S i ^ 2) = (6.85 * p / 52) ^ 2)
    (he : (∑ i, (C i + k * S i) ^ 2) ≤ (0.44 * p ^ 2) ^ 2) :
    ∃ K : ℝ, 5.05 ≤ K ∧ K ≤ 12.35 ∧ (∑ i, C i * S i) = -(K * (∑ i, S i ^ 2)) := by
  let m := ∑ i, S i ^ 2
  have hm : 0 ≤ m := sum_nonneg fun _ _ => sq_nonneg _
  have h : |(∑ i, C i * S i) + k * m| ≤ 3.35 * m := by
    have heq : (∑ i, C i * S i) + k * m = ∑ i, (C i + k * S i) * S i := by
      unfold m
      rw [mul_sum, ← sum_add_distrib]
      exact sum_congr rfl fun i _ => by ring
    rw [heq]
    calc
      _ ≤ 0.44 * p ^ 2 * (6.85 * p / 52) := by
        apply le_of_sq_le_sq _ (by positivity)
        rw [sq_abs, mul_pow]
        exact (sum_mul_sq_le_sq_mul_sq univ (fun i => C i + k * S i) S).trans
          (mul_le_mul he hs.le hm (sq_nonneg _))
      _ ≤ 3.35 * m := by
        unfold m
        rw [hs, sq (6.85 * p / 52), ← mul_assoc]
        apply mul_le_mul_of_nonneg_right _ (by positivity)
        linarith only [mul_le_mul_of_nonneg_right hp' hp, hp]
  obtain ⟨h₁, h₂⟩ := abs_le.mp h
  rcases hm.eq_or_lt with hm₀ | hm₀
  · refine ⟨k, by linarith only [hk], by linarith only [hk'], ?_⟩
    change (∑ i, C i * S i) = -(k * m)
    linarith only [h₁, h₂, hm₀]
  · refine ⟨-(∑ i, C i * S i) / m, (le_div_iff₀ hm₀).mpr ?_, (div_le_iff₀ hm₀).mpr ?_, ?_⟩
    · linarith only [h₂, mul_le_mul_of_nonneg_right hk.le hm]
    · linarith only [h₁, mul_le_mul_of_nonneg_right hk'.le hm]
    · rw [div_mul_cancel₀ _ hm₀.ne', neg_neg]

end HarmonicMap
