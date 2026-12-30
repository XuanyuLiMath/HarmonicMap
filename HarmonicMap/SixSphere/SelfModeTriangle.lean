module

public import HarmonicMap.Defs.SelfMode
import HarmonicMap.SixSphere.SelfModeComponents
import HarmonicMap.SixSphere.SelfModeTangent
import HarmonicMap.SixSphere.SelfModeDirectional
import HarmonicMap.SixSphere.SelfModeSelection
import Mathlib.Tactic.Linarith

/-!
# Vanishing entries above the diagonal of (TM)

III.2C.3, `main.tex` lines 11350–11436. Both contraction pairings
vanish in every direction. The distinct rotation eigenvalues then
force the product pairing to vanish as well.
-/

open MeasureTheory
open scoped RealInnerProductSpace

public section

namespace HarmonicMap

local notation "𝔽" => EuclideanSpace ℝ (Fin (5 + 1))
local notation "𝓛" => Lp ℝ 2 (sphereMeasure 𝔽)

private theorem triangle_zero {w d e : 𝔽} {b c : Fin 6 → 𝓛} {ρ τ : ℝ}
    (hs : (τ - ρ) * selfModeProduct w b c =
      ⟪selfModeContract c, selfModeAxis w b⟫ - ⟪selfModeContract b, selfModeAxis w c⟫)
    (hlt : τ < ρ)
    (h₁ : ∀ a, ⟪selfModeContract b, selfModeAxis a c⟫ = 0)
    (h₂ : ∀ a, ⟪selfModeContract c, selfModeAxis a b⟫ = 0) :
    selfModeInteraction w d e b c = 0 := by
  rw [h₂, h₁, sub_zero] at hs
  have hp := (mul_eq_zero.mp hs).resolve_left (sub_ne_zero.mpr hlt.ne)
  rw [selfModeInteraction, h₁, h₂, hp, add_zero, add_zero]

/-- A tangent input cannot pair with the next raising component. -/
theorem self_mode_na (i : ℕ) {b : Fin 6 → 𝓛} (hb : ∀ k, b k ∈ sphericalHarmonic 5 i)
    (hz : selfModeContract b = 0) {ψ : 𝓛} (hψ : ψ ∈ sphericalHarmonic 5 (i + 2))
    (w d e : 𝔽) :
    let c := selfModeEmbed (i + 1) (selfModeU (i + 1)) ψ
    selfModeInteraction w d e b c = 0 := by
  intro c
  have hC := self_mode_raise_component (i + 1) hψ
  refine triangle_zero (self_mode_signed_pair (b := b) (c := c)
    (self_mode_tangent_component i hb hz) hC.2.2.2 w) ?_ ?_ ?_
  · linarith only [Nat.cast_nonneg (α := ℝ) (i + 1)]
  · intro a
    rw [hz, inner_zero_left]
  · intro a
    refine self_mode_selection a (show i + 2 ≠ i by omega) ?_ hb
    rw [hC.2.1]
    exact Submodule.smul_mem _ _ hψ

/-- A lowering input cannot pair with the next raising component. -/
theorem self_mode_la (j : ℕ) {φ ψ : 𝓛} (hφ : φ ∈ sphericalHarmonic 5 j)
    (hψ : ψ ∈ sphericalHarmonic 5 (j + 3)) (w d e : 𝔽) :
    let b := selfModeEmbed (j + 1) (selfModeV (j + 1)) φ
    let c := selfModeEmbed (j + 2) (selfModeU (j + 2)) ψ
    selfModeInteraction w d e b c = 0 := by
  intro b c
  have hB := self_mode_lower_component j hφ
  have hC := self_mode_raise_component (j + 2) hψ
  refine triangle_zero (self_mode_signed_pair (b := b) (c := c) hB.2.2.2 hC.2.2.2 w) ?_ ?_ ?_
  · linarith only [Nat.cast_nonneg (α := ℝ) (j + 2), Nat.cast_nonneg (α := ℝ) j]
  · intro a
    refine self_mode_selection a (show j ≠ j + 2 by omega) ?_ hC.1
    rw [hB.2.1]
    exact Submodule.smul_mem _ _ hφ
  · intro a
    refine self_mode_selection a (show j + 3 ≠ j + 1 by omega) ?_ hB.1
    rw [hC.2.1]
    exact Submodule.smul_mem _ _ hψ

/-- A lowering input cannot pair with the next tangent component. -/
theorem self_mode_ln (j : ℕ) {φ : 𝓛} (hφ : φ ∈ sphericalHarmonic 5 j)
    {c : Fin 6 → 𝓛} (hc : ∀ k, c k ∈ sphericalHarmonic 5 (j + 2))
    (hz : selfModeContract c = 0) (w d e : 𝔽) :
    let b := selfModeEmbed (j + 1) (selfModeV (j + 1)) φ
    selfModeInteraction w d e b c = 0 := by
  intro b
  have hB := self_mode_lower_component j hφ
  refine triangle_zero (self_mode_signed_pair (b := b) (c := c)
    hB.2.2.2 (self_mode_tangent_component (j + 2) hc hz) w) ?_ ?_ ?_
  · linarith only [Nat.cast_nonneg (α := ℝ) j]
  · intro a
    refine self_mode_selection a (show j ≠ j + 2 by omega) ?_ hc
    rw [hB.2.1]
    exact Submodule.smul_mem _ _ hφ
  · intro a
    rw [hz, inner_zero_left]

end HarmonicMap
