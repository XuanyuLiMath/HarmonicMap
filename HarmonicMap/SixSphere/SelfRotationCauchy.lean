module

public import Mathlib.Analysis.InnerProductSpace.Basic
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import HarmonicMap.SixSphere.SelfPairSum
import Mathlib.Tactic.Linarith

/-!
# Cauchy–Schwarz for the rotation slices

In `main.tex` III.1.18, lines 8730–8738, pair the two orientations
before applying Cauchy–Schwarz. Each off-diagonal slice of the higher
degree then occurs exactly once.
-/

open Finset
open scoped RealInnerProductSpace

public section

namespace HarmonicMap

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

private theorem rotation_pair (x y p q : E) :
    (⟪x, p⟫ - ⟪y, q⟫) ^ 2 ≤ (‖x‖ ^ 2 + ‖y‖ ^ 2) * (‖p‖ ^ 2 + ‖q‖ ^ 2) := by
  have h : |⟪x, p⟫ - ⟪y, q⟫| ≤ ‖x‖ * ‖p‖ + ‖y‖ * ‖q‖ := by
    obtain ⟨hx, hx'⟩ := abs_le.mp (abs_real_inner_le_norm x p)
    obtain ⟨hy, hy'⟩ := abs_le.mp (abs_real_inner_le_norm y q)
    exact abs_le.mpr ⟨by linarith only [hx, hy'], by linarith only [hx', hy]⟩
  rw [← sq_abs]
  refine (pow_le_pow_left₀ (abs_nonneg _) h 2).trans ?_
  linarith only [sq_nonneg (‖x‖ * ‖q‖ - ‖y‖ * ‖p‖)]

/-- A skew coefficient matrix of upper-triangle mass at most one pairs the lower-degree
components against the off-diagonal higher-degree slices. -/
theorem self_rotation_cauchy {b : Fin 7 → Fin 7 → ℝ}
    (hb : ∀ i h, b i h = -b h i) (hb' : ∑ i, ∑ h ∈ Ioi i, b i h ^ 2 ≤ 1)
    (P : Fin 7 → E) (R : Fin 7 → Fin 7 → E) :
    (∑ i, ∑ h, b i h * ⟪P i, R i h⟫) ^ 2 ≤
      (∑ i, ‖P i‖ ^ 2) * ∑ h, ∑ i ∈ univ.erase h, ‖R i h‖ ^ 2 := by
  let M := ∑ i, ‖P i‖ ^ 2
  let S := fun i h => ‖R i h‖ ^ 2 + ‖R h i‖ ^ 2
  have hm : 0 ≤ M := sum_nonneg fun _ _ => sq_nonneg _
  have hs (i h) : 0 ≤ S i h := add_nonneg (sq_nonneg _) (sq_nonneg _)
  have hsum : (∑ h, ∑ i ∈ univ.erase h, ‖R i h‖ ^ 2) = ∑ i, ∑ h ∈ Ioi i, S i h := by
    simp only [← filter_ne', sum_filter]
    rw [self_pair_sum _ (by intro i; simp)]
    refine sum_congr rfl fun i _ => sum_congr rfl fun h hh => ?_
    have he := (mem_Ioi.mp hh).ne
    rw [ite_eq_left he.symm, ite_eq_left he]
    exact add_comm _ _
  have hdiag (i) : b i i = 0 := by linarith only [hb i i]
  rw [self_pair_sum _ (by intro i; rw [hdiag, zero_mul]), hsum]
  simp only [mul_sum]
  refine le_trans ?_ (mul_le_of_le_one_left
    (sum_nonneg fun i _ => sum_nonneg fun h _ => mul_nonneg hm (hs i h)) hb')
  refine sum_sq_le_sum_mul_sum_of_sq_le_mul univ
    (fun i _ => sum_nonneg fun h _ => sq_nonneg (b i h))
    (fun i _ => sum_nonneg fun h _ => mul_nonneg hm (hs i h)) fun i _ => ?_
  refine sum_sq_le_sum_mul_sum_of_sq_le_mul (Ioi i)
    (fun h _ => sq_nonneg (b i h)) (fun h _ => mul_nonneg hm (hs i h)) fun h hh => ?_
  have hpair : ‖P i‖ ^ 2 + ‖P h‖ ^ 2 ≤ M := by
    unfold M
    rw [← add_sum_erase univ _ (mem_univ i)]
    exact add_le_add le_rfl (single_le_sum (fun k _ => sq_nonneg (‖P k‖))
      (mem_erase.mpr ⟨(mem_Ioi.mp hh).ne.symm, mem_univ h⟩))
  rw [hb h i, neg_mul, ← sub_eq_add_neg, ← mul_sub, mul_pow]
  exact mul_le_mul_of_nonneg_left ((rotation_pair (P i) (P h) (R i h) (R h i)).trans
    (mul_le_mul_of_nonneg_right hpair (hs i h))) (sq_nonneg _)

end HarmonicMap
