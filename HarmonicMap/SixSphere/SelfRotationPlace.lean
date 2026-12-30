module

public import Mathlib.Analysis.InnerProductSpace.Basic
import Mathlib.Algebra.BigOperators.Group.Finset.Piecewise
import Mathlib.Tactic.Ring

/-!
# Pair placements in the fourth-order tensor

III.1.18, `main.tex` lines 8760–8810. Use twice the coordinate
insertion before normalization. The four scalar contractions keep
the two orientations of each source pair explicit.
-/

open Finset
open scoped RealInnerProductSpace

public section

namespace HarmonicMap

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

local notation "I" => Fin 7

private theorem rotation_insert (h : I) (X : I → I → I → E) (P : I → I → I → I → E) :
    let Q := fun a b c d => (if a = h then X b c d else 0) + if b = h then X a c d else 0
    (∑ a, ∑ b, ∑ c, ∑ d, ⟪Q a b c d, P a b c d⟫) =
      (∑ i, ∑ c, ∑ d, ⟪X i c d, P h i c d⟫) +
        ∑ i, ∑ c, ∑ d, ⟪X i c d, P i h c d⟫ := by
  intro Q
  simp only [Q, inner_add_left, sum_add_distrib]
  congr 1
  · rw [sum_eq_single h]
    · simp
    · intro i _ hi
      simp [hi]
    · simp
  · exact sum_congr rfl fun i _ => by
      rw [sum_eq_single h]
      · simp
      · intro k _ hk
        simp [hk]
      · simp

/-- The unscaled pairing, identity, partial swap and double swap of the
two pairs of source indices for one fixed target direction. -/
theorem self_rotation_place (h : I) (X : I → I → I → E) (G : I → I → I → I → E)
    (hX : ∀ c d, X h c d = 0) (hs : ∀ i c d, X i c d = X i d c)
    (hG : ∀ a b c d, G a b c d = G b a c d) :
    let Q := fun a b c d => (if a = h then X b c d else 0) + if b = h then X a c d else 0
    (∑ a, ∑ b, ∑ c, ∑ d, ⟪Q a b c d, G a b c d⟫) =
        2 * ∑ i, ∑ c, ∑ d, ⟪X i c d, G h i c d⟫ ∧
      (∑ a, ∑ b, ∑ c, ∑ d, ‖Q a b c d‖ ^ 2) =
        2 * ∑ i, ∑ c, ∑ d, ‖X i c d‖ ^ 2 ∧
      (∑ a, ∑ b, ∑ c, ∑ d, ⟪Q a b c d, Q a c b d⟫) =
        (∑ i, ∑ l, ∑ d, ⟪X i l d, X l i d⟫) + (∑ i, ∑ d, ‖X i h d‖ ^ 2) ∧
      (∑ a, ∑ b, ∑ c, ∑ d, ⟪Q a b c d, Q c d a b⟫) =
        4 * ∑ i, ∑ l, ⟪X i h l, X l h i⟫ := by
  intro Q
  have h₁ (i c d) : Q h i c d = X i c d := by simp [Q, hX]
  have h₂ (i c d) : Q i h c d = X i c d := by simp [Q, hX]
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [rotation_insert h X G, two_mul]
    exact congrArg (_ + ·) (sum_congr rfl fun i _ => sum_congr rfl fun c _ =>
      sum_congr rfl fun d _ => by rw [hG i h])
  · have h := rotation_insert h X Q
    change (∑ a, ∑ b, ∑ c, ∑ d, ⟪Q a b c d, Q a b c d⟫) = _ at h
    simpa only [h₁, h₂, real_inner_self_eq_norm_sq, two_mul] using h
  · have hp := rotation_insert h X (fun a b c d => Q a c b d)
    refine hp.trans ?_
    simp only [h₁]
    congr 1
    refine sum_congr rfl fun i _ => ?_
    by_cases hi : i = h
    · subst i
      simp [hX]
    rw [sum_eq_single h]
    · simp only [h₂, real_inner_self_eq_norm_sq]
    · intro k _ hk
      simp [Q, hi, hk]
    · simp
  · have hp := rotation_insert h X (fun a b c d => Q c d a b)
    have step (i : I) : (∑ c, ∑ d, ⟪X i c d, Q c d h i⟫) =
        2 * ∑ l, ⟪X i h l, X l h i⟫ := by
      simp only [Q, inner_add_right, sum_add_distrib]
      rw [two_mul]
      congr 1
      · rw [sum_eq_single h]
        · simp
        · intro k _ hk
          simp [hk]
        · simp
      · refine sum_congr rfl fun l _ => ?_
        rw [sum_eq_single h]
        · simp only [ite_true, hs i l h]
        · intro k _ hk
          simp [hk]
        · simp
    have hq (c d i) : Q c d i h = Q c d h i := by
      simp only [Q, hs _ i h]
    refine hp.trans ?_
    simp only [hq, step, ← mul_sum]
    ring

end HarmonicMap
