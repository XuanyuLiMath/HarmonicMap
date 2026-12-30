module

public import HarmonicMap.Defs.SelfMode
import HarmonicMap.SixSphere.SelfModeComponents
import HarmonicMap.SixSphere.SelfModeTangent
import HarmonicMap.SixSphere.SelfModeSelection
import HarmonicMap.SixSphere.SelfModeDirectional
import HarmonicMap.SixSphere.SelfModeLine
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# The raising column of the adjacent angular form

III.2C.3 (TM), `main.tex` lines 11336–11436. With an input in Aᵢ
each entry is a multiple of its scalar pairing with the axial
component of the output. The formulas also apply at i = 0.
-/

open MeasureTheory Finset
open scoped RealInnerProductSpace

public section

namespace HarmonicMap

local notation "𝔽" => EuclideanSpace ℝ (Fin (5 + 1))
local notation "𝓛" => Lp ℝ 2 (sphereMeasure 𝔽)

/-- Aᵢ to Aᵢ₊₁ in terms of the axis component of the output. -/
theorem self_mode_aa (i : ℕ) {φ ψ : 𝓛} (hφ : φ ∈ sphericalHarmonic 5 (i + 1))
    (hψ : ψ ∈ sphericalHarmonic 5 (i + 2)) (a : 𝔽) (w d e : ℝ) :
    let b := selfModeEmbed i (selfModeU i) φ
    let c := selfModeEmbed (i + 1) (selfModeU (i + 1)) ψ
    selfModeInteraction (w • a) (d • a) (e • a) b c =
      selfModeU i * (w + d) * ⟪φ, selfModeAxis a c⟫ := by
  intro b c
  obtain ⟨hb, hg, _, hρ⟩ := self_mode_raise_component i hφ
  obtain ⟨_, hf, _, hτ⟩ := self_mode_raise_component (i + 1) hψ
  have hz : ⟪selfModeContract c, selfModeAxis a b⟫ = 0 := by
    refine self_mode_selection a (i := i + 2) (by omega : i + 2 ≠ i) ?_ hb
    rw [hf]
    exact Submodule.smul_mem _ _ hψ
  have h := self_mode_signed_pair hρ hτ a
  have he : -(((i + 1 : ℕ) : ℝ)) - -(i : ℝ) = -1 := by push_cast; ring
  change (-(((i + 1 : ℕ) : ℝ)) - -(i : ℝ)) * selfModeProduct a b c =
    ⟪selfModeContract c, selfModeAxis a b⟫ - ⟪selfModeContract b, selfModeAxis a c⟫ at h
  rw [he, hz, neg_one_mul, zero_sub, neg_inj] at h
  rw [self_mode_line, h, hz, hg, real_inner_smul_left]
  ring

/-- Aᵢ to a tangential mode of degree i + 1. -/
theorem self_mode_an (i : ℕ) {φ : 𝓛} (hφ : φ ∈ sphericalHarmonic 5 (i + 1))
    {c : Fin 6 → 𝓛} (hc : ∀ k, c k ∈ sphericalHarmonic 5 (i + 1))
    (hz : selfModeContract c = 0) (a : 𝔽) (w d e : ℝ) :
    let b := selfModeEmbed i (selfModeU i) φ
    selfModeInteraction (w • a) (d • a) (e • a) b c =
      -(selfModeU i / ((i : ℝ) + 1)) * (w - (i + 1) * d) * ⟪φ, selfModeAxis a c⟫ := by
  intro b
  obtain ⟨_, hg, _, hρ⟩ := self_mode_raise_component i hφ
  have hτ := self_mode_tangent_component (i + 1) hc hz
  have h := self_mode_signed_pair hρ hτ a
  rw [hz, inner_zero_left, zero_sub, hg, real_inner_smul_left] at h
  have ht : selfModeProduct a b c =
      -(selfModeU i * ⟪φ, selfModeAxis a c⟫) / ((i : ℝ) + 1) := by
    rw [eq_div_iff (by positivity), mul_comm, add_comm]
    rwa [sub_neg_eq_add] at h
  rw [self_mode_line, ht, hz, inner_zero_left, hg, real_inner_smul_left]
  field_simp
  ring

/-- Aᵢ to Lᵢ₊₁. Both contractions contribute. -/
theorem self_mode_al (i : ℕ) {φ ψ : 𝓛} (hφ : φ ∈ sphericalHarmonic 5 (i + 1))
    (hψ : ψ ∈ sphericalHarmonic 5 i) (a : 𝔽) (w d e : ℝ) :
    let b := selfModeEmbed i (selfModeU i) φ
    let c := selfModeEmbed (i + 1) (selfModeV (i + 1)) ψ
    selfModeInteraction (w • a) (d • a) (e • a) b c =
      (2 * selfModeU i / (((i : ℝ) + 1) * (i + 2))) *
        (w + ((i : ℝ) + 1) * (i + 2) / 2 * d + ((i : ℝ) + 3) * (i + 4) / 2 * e) *
          ⟪φ, selfModeAxis a c⟫ := by
  intro b c
  obtain ⟨_, hg, _, _⟩ := self_mode_raise_component i hφ
  obtain ⟨h₁, h₂⟩ := self_mode_directional i hφ hψ a (selfModeU i) (selfModeV (i + 1))
  change ⟪selfModeContract b, selfModeAxis a c⟫ =
    (((i : ℝ) + 1) * (i + 2) / 2) * selfModeProduct a b c at h₁
  change ⟪selfModeContract c, selfModeAxis a b⟫ =
    (((i : ℝ) + 3) * (i + 4) / 2) * selfModeProduct a b c at h₂
  rw [self_mode_line, h₁, h₂]
  rw [hg, real_inner_smul_left] at h₁
  have ht : selfModeProduct a b c =
      (selfModeU i * ⟪φ, selfModeAxis a c⟫) / (((i : ℝ) + 1) * (i + 2) / 2) := by
    rw [eq_div_iff (by positivity), mul_comm, h₁]
  rw [ht]
  field_simp

end HarmonicMap
