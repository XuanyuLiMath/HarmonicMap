module

public import Mathlib.Analysis.InnerProductSpace.Basic
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Algebra.BigOperators.Field
import Mathlib.Tactic.Linarith

/-!
# Partial swaps in the rotation estimate

In `main.tex` III.1.18, lines 8782–8801, the skew matrix has zero
diagonal. The unused terms at the two endpoints pay the separate
square in the partial swap. The last column contributes zero.
-/

open Finset
open scoped RealInnerProductSpace

public section

namespace HarmonicMap

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

private theorem rotation_partial_coeff {b : Fin 7 → Fin 7 → ℝ}
    (hb : ∀ i h, b i h = -b h i) (hb' : ∀ i, ∑ h, b i h ^ 2 ≤ 1) (i l : Fin 7) :
    (∑ h, |b i h * b l h|) + b i l ^ 2 ≤ 1 := by
  have hdiag (j) : b j j = 0 := by linarith only [hb j j]
  have hpoint (h : Fin 7) :
      2 * |b i h * b l h| + (if h = l then b i h ^ 2 else 0) +
        (if h = i then b l h ^ 2 else 0) ≤ b i h ^ 2 + b l h ^ 2 := by
    by_cases hi : h = i
    · subst h
      simp [hdiag]
    by_cases hl : h = l
    · subst h
      simp [hdiag]
    rw [ite_eq_right hl, ite_eq_right hi, abs_mul]
    have hs := sq_nonneg (|b i h| - |b l h|)
    rw [sub_sq, sq_abs, sq_abs] at hs
    linarith only [hs]
  have hs := sum_le_sum (s := univ) fun h _ => hpoint h
  simp only [sum_add_distrib, ← mul_sum, sum_ite_eq', mem_univ, ite_true] at hs
  rw [hb l i, neg_sq] at hs
  linarith only [hs, hb' i, hb' l]

private theorem rotation_partial_row (c : Fin 7 → ℝ) (F : Fin 7 → Fin 7 → E) :
    (∑ i, ∑ l, c i * c l * ⟪F i l, F l i⟫) ≤
      ∑ i, ∑ l, |c i * c l| * ‖F i l‖ ^ 2 := by
  let T := fun i l => |c i * c l| * ‖F i l‖ ^ 2
  refine le_trans (b := ∑ i, ∑ l, (T i l + T l i) / 2) ?_ (le_of_eq ?_)
  · refine sum_le_sum fun i _ => sum_le_sum fun l _ => ?_
    have hp : |⟪F i l, F l i⟫| ≤ (‖F i l‖ ^ 2 + ‖F l i‖ ^ 2) / 2 := by
      refine (abs_real_inner_le_norm _ _).trans ?_
      linarith only [sq_nonneg (‖F i l‖ - ‖F l i‖)]
    refine (le_abs_self _).trans ?_
    rw [abs_mul]
    unfold T
    rw [mul_comm (c l) (c i)]
    linarith only [mul_le_mul_of_nonneg_left hp (abs_nonneg (c i * c l))]
  · simp only [← sum_div, sum_add_distrib]
    rw [sum_comm (f := fun i l => T l i)]
    unfold T
    linarith

/-- Partial swap bound for one fixed remaining index of the rotation tensor. -/
theorem self_rotation_partial {b : Fin 7 → Fin 7 → ℝ} (hb : ∀ i h, b i h = -b h i)
    (hb' : ∀ i, ∑ h, b i h ^ 2 ≤ 1) (hl : ∀ i, b i (Fin.last 6) = 0)
    (F : Fin 7 → Fin 7 → E) :
    (∑ h, ∑ i, ∑ l, b i h * b l h * ⟪F i l, F l i⟫) +
        (∑ h, ∑ i, b i h ^ 2 * ‖F i h‖ ^ 2) ≤
      ∑ i, ∑ l ∈ univ.erase (Fin.last 6), ‖F i l‖ ^ 2 := by
  refine le_trans (add_le_add (sum_le_sum fun h _ =>
    rotation_partial_row (fun i => b i h) F) le_rfl) ?_
  rw [sum_comm, sum_comm (f := fun h i => b i h ^ 2 * ‖F i h‖ ^ 2), ← sum_add_distrib]
  refine sum_le_sum fun i _ => ?_
  rw [sum_comm, ← sum_add_distrib, ← sum_erase_add univ _ (mem_univ (Fin.last 6))]
  have hlast (h) : b (Fin.last 6) h = 0 := by rw [hb, hl, neg_zero]
  simp only [hlast, hl, mul_zero, abs_zero, zero_mul, sum_const_zero, zero_pow (by decide : 2 ≠ 0),
    add_zero]
  refine sum_le_sum fun l _ => ?_
  rw [← sum_mul, ← add_mul]
  exact mul_le_of_le_one_left (sq_nonneg _) (rotation_partial_coeff hb hb' i l)

end HarmonicMap
