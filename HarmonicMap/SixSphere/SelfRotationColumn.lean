module

public import HarmonicMap.SixSphere.SelfRotationSym
public import HarmonicMap.SixSphere.SelfRotationPlace

/-!
# Symmetrized fourth-degree pairing for a single column

III.1.18, `main.tex` lines 8760–8818. Express the squared pairing
using the identity term, the four partial swaps and the exchange
of both pairs. Keep the exact three contributions so that a later
restriction of the quadratic tensor can still be used.
-/

open Finset
open scoped RealInnerProductSpace

public section

namespace HarmonicMap

local notation "I" => Fin 7

/-- The six source pairings after collapsing the indicators at index `h`. -/
theorem self_rotation_column {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (h : I) (X : I → I → I → E) (G : I → I → I → I → E)
    (hX : ∀ c d, X h c d = 0) (hs : ∀ i c d, X i c d = X i d c)
    (hG₁ : ∀ a b c d, G a b c d = G b a c d)
    (hG₂ : ∀ a b c d, G a b c d = G a c b d)
    (hG₃ : ∀ a b c d, G a b c d = G a b d c) :
    let M := ∑ i, ∑ c, ∑ d, ‖X i c d‖ ^ 2
    let P := (∑ i, ∑ l, ∑ d, ⟪X i l d, X l i d⟫) + (∑ i, ∑ d, ‖X i h d‖ ^ 2)
    let D := ∑ i, ∑ l, ⟪X i h l, X l h i⟫
    let S := M + 2 * P + 2 * D
    0 ≤ S ∧ (∑ i, ∑ c, ∑ d, ⟪X i c d, G h i c d⟫) ^ 2 ≤
      S / 12 * ∑ a, ∑ b, ∑ c, ∑ d, ‖G a b c d‖ ^ 2 := by
  intro M P D S
  let Q := fun a b c d => (if a = h then X b c d else 0) + if b = h then X a c d else 0
  have h₁ (a b c d) : Q a b c d = Q b a c d := add_comm _ _
  have h₂ (a b c d) : Q a b c d = Q a b d c := by unfold Q; rw [hs b c d, hs a c d]
  have hq := self_rotation_sym Q G h₁ h₂ hG₁ hG₂ hG₃
  obtain ⟨hp, hm, hr, hd⟩ := self_rotation_place h X G hX hs hG₁
  change (∑ a, ∑ b, ∑ c, ∑ d, ⟪Q a b c d, G a b c d⟫) = _ at hp
  change (∑ a, ∑ b, ∑ c, ∑ d, ‖Q a b c d‖ ^ 2) = 2 * M at hm
  change (∑ a, ∑ b, ∑ c, ∑ d, ⟪Q a b c d, Q a c b d⟫) = P at hr
  change (∑ a, ∑ b, ∑ c, ∑ d, ⟪Q a b c d, Q c d a b⟫) = 4 * D at hd
  dsimp only at hq
  simp only [sum_add_distrib, ← mul_sum, hp, hm, hr, hd] at hq
  unfold S
  constructor
  · linarith only [hq.1]
  · linarith only [hq.2]

end HarmonicMap
