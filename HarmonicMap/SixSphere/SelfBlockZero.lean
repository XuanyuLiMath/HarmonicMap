module

public import HarmonicMap.Defs.SelfBlock

/-!
# Zero coordinates of angular blocks

III.2C.3, `main.tex` lines 11397–11440. Empty coordinates vanish
identically, including those outside the scalar chain range.
-/

open MeasureTheory Finset
open scoped RealInnerProductSpace

public section

namespace HarmonicMap

local notation "𝔽" => EuclideanSpace ℝ (Fin (5 + 1))
local notation "𝓛" => Lp ℝ 2 (sphereMeasure 𝔽)


variable (a : 𝔽) (i p : ℕ)

/-- The zero primitive gives the zero raising mode. -/
theorem self_chain_raise_zero : selfChainRaise a i p 0 = 0 := by
  funext k
  simp [selfChainRaise, selfModeEmbed]

/-- The zero primitive gives the zero lowering mode. -/
theorem self_chain_lower_zero : selfChainLower a i p 0 = 0 := by
  unfold selfChainLower
  split
  · funext k
    simp [selfModeEmbed]
  · rfl

/-- The zero primitive gives the zero tangent mode. -/
theorem self_chain_tangent_zero : selfChainTangent a i p 0 = 0 := by
  have h : selfModeAxial a 0 = 0 := by
    funext k
    simp [selfModeAxial]
  simp only [selfChainTangent, selfChainResidual, map_zero, h, self_chain_raise_zero,
    self_chain_lower_zero, smul_zero, add_zero, sub_zero]

/-- A valid block beyond the last raising input vanishes. -/
theorem self_block_absent {x : Fin 3 → 𝓛} (hx : selfBlockValid a i p x) (hp : i + 1 < p) :
    selfBlockField a i p x = 0 := by
  obtain ⟨_, h₁, h₂, _, h₃⟩ := hx
  rw [selfBlockField, h₁ hp, h₂ (by omega), h₃ (by omega), self_chain_raise_zero,
    self_chain_tangent_zero, self_chain_lower_zero, add_zero, add_zero]

end HarmonicMap
