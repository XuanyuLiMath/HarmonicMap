module

public import Mathlib.Analysis.InnerProductSpace.Basic
import Mathlib.Algebra.BigOperators.Field
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# The weight in the double swap estimate

In `main.tex` III.1.18, lines 8802–8818, average the row weights
using symmetry. Off the diagonal the averaged weight is nonnegative.
On the diagonal use the trace estimate for the diagonal part alone.
-/

open Finset

public section

namespace HarmonicMap

/-- The weighted full norm pays for the off-diagonal pairs among the first six axes. -/
theorem self_rotation_weight {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {x : Fin 7 → ℝ} (hx : Antitone x) (hx0 : 0 ≤ x 6) (h₆ : 0.53 ≤ x 5)
    (ht : ∀ C : Fin 7 → Fin 7 → E, (∀ i j, C i j = C j i) → (∑ i, C i i = 0) →
      0.135 * (∑ i, ∑ j, ‖C i j‖ ^ 2) ≤ ∑ i, x i * ∑ j, ‖C i j‖ ^ 2)
    (F : Fin 7 → Fin 7 → E) (hs : ∀ i j, F i j = F j i) (hf : ∑ i, F i i = 0)
    {b : Fin 7 → ℝ} (hb : ∀ h l, h ≠ l → h ≠ Fin.last 6 → l ≠ Fin.last 6 →
      b h ^ 2 + b l ^ 2 ≤ 1.33 * ((x h + x l) / 2 - 0.135)) :
    (∑ h, ∑ l, if h ≠ l ∧ h ≠ Fin.last 6 ∧ l ≠ Fin.last 6 then
      (b h ^ 2 + b l ^ 2) * ‖F h l‖ ^ 2 else 0) ≤
      1.33 * ((∑ h, x h * ∑ l, ‖F h l‖ ^ 2) - 0.135 * ∑ h, ∑ l, ‖F h l‖ ^ 2) := by
  let G := fun (A : Fin 7 → Fin 7 → E) i j => 1.33 * ((x i + x j) / 2 - 0.135) * ‖A i j‖ ^ 2
  have hsum (A : Fin 7 → Fin 7 → E) (hA : ∀ i j, A i j = A j i) :
      (∑ i, ∑ j, G A i j) =
        1.33 * ((∑ i, x i * ∑ j, ‖A i j‖ ^ 2) - 0.135 * ∑ i, ∑ j, ‖A i j‖ ^ 2) := by
    let W := fun i j => (x i - 0.135) * ‖A i j‖ ^ 2
    have hpair (i j) : G A i j = 1.33 * ((W i j + W j i) / 2) := by
      unfold G W
      rw [hA i j]
      ring
    simp only [hpair, ← mul_sum, ← sum_div, sum_add_distrib]
    rw [sum_comm (f := fun i j => W j i)]
    simp only [W, sub_mul, sum_sub_distrib, ← mul_sum]
    ring
  let D := fun i j => if i = j then F i j else 0
  have hD (i j) : D i j = D j i := by
    by_cases h : i = j
    · rw [h]
    · simp [D, h, Ne.symm h]
  have hd : 0 ≤ ∑ i, ∑ j, G D i j := by
    rw [hsum D hD]
    exact mul_nonneg (by norm_num) (sub_nonneg.mpr (ht D hD (by simpa [D] using hf)))
  have hmin (i : Fin 7) : 0 ≤ x i := hx0.trans (hx (Fin.le_last i))
  rw [← hsum F hs]
  refine le_trans (le_add_of_nonneg_right hd) ?_
  rw [← sum_add_distrib]
  refine sum_le_sum fun h _ => ?_
  rw [← sum_add_distrib]
  refine sum_le_sum fun l _ => ?_
  by_cases he : h = l
  · subst l
    simp [G, D]
  have hz : G D h l = 0 := by simp [G, D, he]
  rw [hz, add_zero]
  split
  · rename_i hp
    exact mul_le_mul_of_nonneg_right (hb h l he hp.2.1 hp.2.2) (sq_nonneg _)
  · have hpos : 0 ≤ 1.33 * ((x h + x l) / 2 - 0.135) := by
      have hfirst : ∀ i j : Fin 7, i ≠ j → i ≤ 5 ∨ j ≤ 5 := by decide
      rcases hfirst h l he with hh | hl
      · linarith only [h₆, hx hh, hmin l]
      · linarith only [h₆, hx hl, hmin h]
    exact mul_nonneg hpos (sq_nonneg _)

end HarmonicMap
