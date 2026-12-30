module

public import HarmonicMap.SixSphere.SelfPairIntegral
import HarmonicMap.SixSphere.SelfAngularPoles
import Mathlib.Tactic.Linarith

/-!
# Adding the two derivative identities

III.5A.2 of `main.tex`. The symmetric and skew modes pay the two
angular costs together. The trace derivative is unchanged.
-/

open MeasureTheory Metric Set
open scoped RealInnerProductSpace

public section

namespace HarmonicMap

local notation "𝔼" => EuclideanSpace ℝ (Fin 7)
local notation "𝕊" => sphere (0 : 𝔼) 1
local notation "μ" => sphereMeasure 𝔼

private theorem ak_integral_four {ρ : Measure ℝ} {F G H K : ℝ → ℝ}
    (hF : Integrable F ρ) (hG : Integrable G ρ) (hH : Integrable H ρ) (hK : Integrable K ρ) :
    Integrable (fun z => F z + G z + H z + K z) ρ ∧
    (∫ z, F z + G z + H z + K z ∂ρ) =
      (∫ z, F z ∂ρ) + (∫ z, G z ∂ρ) + (∫ z, H z ∂ρ) + (∫ z, K z ∂ρ) := by
  have i₁ : Integrable (fun z => F z + G z) ρ := hF.add hG
  have i₂ : Integrable (fun z => F z + G z + H z) ρ := i₁.add hH
  exact ⟨i₂.add hK, by rw [integral_add i₂ hK, integral_add i₁ hH, integral_add hF hG]⟩

/-- Two weighted derivative identities and a pointwise comparison give an integrated bound. -/
theorem self_ak_combine (a : 𝔼) (ha : ‖a‖ = 1)
    (U₁ V₁ W₁ U₂ V₂ W₂ H A R : ℝ → ℝ) :
    let ρ := (μ).map (fun ξ : 𝕊 => (⟪(ξ : 𝔼), a⟫ : ℝ))
    (Integrable U₁ ρ ∧ Integrable V₁ ρ ∧ Integrable W₁ ρ ∧
      (∫ z, U₁ z ∂ρ) = (∫ z, W₁ z ∂ρ) + (∫ z, V₁ z ∂ρ)) →
    (Integrable U₂ ρ ∧ Integrable V₂ ρ ∧ Integrable W₂ ρ ∧
      (∫ z, U₂ z ∂ρ) = (∫ z, W₂ z ∂ρ) + (∫ z, V₂ z ∂ρ)) →
    ContinuousOn H (Icc (-1) 1) → ContinuousOn A (Icc (-1) 1) → ContinuousOn R (Icc (-1) 1) →
    (∀ z ∈ Icc (-1 : ℝ) 1, A z ≤ V₁ z + V₂ z + R z) →
    Integrable (fun z => W₁ z + W₂ z + H z + A z) ρ ∧
    Integrable (fun z => U₁ z + U₂ z + H z + R z) ρ ∧
    (∫ z, W₁ z + W₂ z + H z + A z ∂ρ) ≤ ∫ z, U₁ z + U₂ z + H z + R z ∂ρ := by
  rintro ρ ⟨iU, iV, iW, e₁⟩ ⟨iU', iV', iW', e₂⟩ cH cA cR h
  have iH : Integrable H ρ := self_pair_integrable a ha cH
  have iA : Integrable A ρ := self_pair_integrable a ha cA
  have iR : Integrable R ρ := self_pair_integrable a ha cR
  have i : Integrable (fun z => V₁ z + V₂ z) ρ := iV.add iV'
  have i' : Integrable (fun z => V₁ z + V₂ z + R z) ρ := i.add iR
  have hm : (∫ z, A z ∂ρ) ≤ ∫ z, V₁ z + V₂ z + R z ∂ρ := by
    apply integral_mono_ae iA i'
    filter_upwards [(self_angular_poles a ha).1] with z hz
    exact h z ⟨by nlinarith, by nlinarith⟩
  rw [integral_add i iR, integral_add iV iV'] at hm
  obtain ⟨iL, hL⟩ := ak_integral_four iW iW' iH iA
  obtain ⟨iK, hK⟩ := ak_integral_four iU iU' iH iR
  refine ⟨iL, iK, ?_⟩
  rw [hL, hK, e₁, e₂]
  linarith only [hm]

end HarmonicMap
