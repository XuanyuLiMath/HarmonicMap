module

public import Mathlib.Analysis.InnerProductSpace.Basic
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Tactic.Linarith

/-!
# Double swap in the quadratic rotation pairing

III.1.18, `main.tex` lines 8802–8818. For the double swap in (SN3),
the opposite coefficient vanishes outside the off-diagonal pairs
of the first six axes. Symmetry of the last two tensor indices then
combines the two edge weights on each such pair.
-/

open Finset
open scoped RealInnerProductSpace

public section

namespace HarmonicMap

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

private theorem rotation_double_pair (a b : ℝ) (x y : E) :
    2 * (a * b * ⟪x, y⟫) ≤ a ^ 2 * ‖x‖ ^ 2 + b ^ 2 * ‖y‖ ^ 2 := by
  have h := sq_nonneg ‖a • x - b • y‖
  simp only [norm_sub_sq_real, real_inner_smul_left, real_inner_smul_right,
    norm_smul, mul_pow, Real.norm_eq_abs, sq_abs] at h
  linarith only [h]

/-- The double swap is bounded by the projection onto the off-diagonal pairs
in the first six axes, with both edge coefficients retained. -/
theorem self_rotation_double {b : Fin 7 → Fin 7 → ℝ}
    (hb : ∀ i h, b i h = -b h i) (hl : ∀ i, b i (Fin.last 6) = 0)
    (F : Fin 7 → Fin 7 → Fin 7 → E) (hs : ∀ i h l, F i h l = F i l h) :
    2 * (∑ h, ∑ i, ∑ l, b i h * b l h * ⟪F i h l, F l h i⟫) ≤
      ∑ i, ∑ h, ∑ l, (if h ≠ l ∧ h ≠ Fin.last 6 ∧ l ≠ Fin.last 6 then
        (b i h ^ 2 + b i l ^ 2) * ‖F i h l‖ ^ 2 else 0) := by
  let W := fun i h l => if h ≠ l ∧ h ≠ Fin.last 6 ∧ l ≠ Fin.last 6 then
    b i h ^ 2 * ‖F i h l‖ ^ 2 else 0
  have hw (i h l) : 0 ≤ W i h l := by
    unfold W
    split
    · exact mul_nonneg (sq_nonneg _) (sq_nonneg _)
    · exact le_rfl
  have hz (h l) (he : ¬ (h ≠ l ∧ h ≠ Fin.last 6 ∧ l ≠ Fin.last 6)) : b l h = 0 := by
    by_cases h₁ : h = l
    · subst l
      linarith only [hb h h]
    by_cases h₂ : h = Fin.last 6
    · rw [h₂, hl]
    have h₃ : l = Fin.last 6 := Classical.byContradiction fun hn => he ⟨h₁, h₂, hn⟩
    rw [hb, h₃, hl, neg_zero]
  have hp (i h l) : 2 * (b i h * b l h * ⟪F i h l, F l h i⟫) ≤ W i h l + W l h i := by
    by_cases h₁ : h ≠ l ∧ h ≠ Fin.last 6 ∧ l ≠ Fin.last 6
    · by_cases h₂ : h ≠ i ∧ h ≠ Fin.last 6 ∧ i ≠ Fin.last 6
      · unfold W
        rw [ite_eq_left h₁, ite_eq_left h₂]
        exact rotation_double_pair _ _ _ _
      · rw [hz h i h₂, zero_mul, zero_mul, mul_zero]
        exact add_nonneg (hw _ _ _) (hw _ _ _)
    · rw [hz h l h₁, mul_zero, zero_mul, mul_zero]
      exact add_nonneg (hw _ _ _) (hw _ _ _)
  calc
    _ ≤ ∑ h, ∑ i, ∑ l, (W i h l + W l h i) := by
      simp only [mul_sum]
      exact sum_le_sum fun h _ => sum_le_sum fun i _ => sum_le_sum fun l _ => hp i h l
    _ = ∑ h, ∑ i, ∑ l, (W i h l + W i h l) := by
      refine sum_congr rfl fun h _ => ?_
      simp only [sum_add_distrib]
      rw [add_right_inj]
      exact sum_comm
    _ = ∑ i, ∑ h, ∑ l, (W i h l + W i l h) := by
      rw [sum_comm]
      refine sum_congr rfl fun i _ => ?_
      simp only [sum_add_distrib]
      rw [add_right_inj]
      exact sum_comm
    _ = _ := by
      refine sum_congr rfl fun i _ => sum_congr rfl fun h _ => sum_congr rfl fun l _ => ?_
      have he : (l ≠ h ∧ l ≠ Fin.last 6 ∧ h ≠ Fin.last 6) ↔
          (h ≠ l ∧ h ≠ Fin.last 6 ∧ l ≠ Fin.last 6) :=
        ⟨fun h' => ⟨h'.1.symm, h'.2.2, h'.2.1⟩, fun h' => ⟨h'.1.symm, h'.2.2, h'.2.1⟩⟩
      simp only [W, he, ← hs i h l]
      split
      · exact (add_mul _ _ _).symm
      · exact add_zero _

end HarmonicMap
