module

public import HarmonicMap.SixSphere.SelfPairIntegral
import HarmonicMap.SixSphere.SelfAngularReflect
import Mathlib.MeasureTheory.Group.MeasurableEquiv
import Mathlib.Tactic.Ring

/-!
# Restoring the signed integral after pairing heights

III.4F.3 of `main.tex`. The low sources and strong costs
already use the parity projections. Only the raw rotation term
needs to be averaged.
-/

open MeasureTheory Metric Set
open scoped RealInnerProductSpace

public section

namespace HarmonicMap

local notation "𝔼" => EuclideanSpace ℝ (Fin 7)
local notation "𝔽" => EuclideanSpace ℝ (Fin 6)
local notation "𝕊" => sphere (0 : 𝔼) 1
local notation "𝕋" => sphere (0 : 𝔽) 1
local notation "μ" => sphereMeasure 𝔼
local notation "σ" => sphereMeasure 𝔽

/-- Integrate the paired estimate and recover the original signed rotation term. -/
theorem self_wh_low_reflect (a : 𝔼) {J M N L K : ℝ → ℝ} :
    let ν := (μ).map (fun ξ : 𝕊 => (⟪(ξ : 𝔼), a⟫ : ℝ))
    Integrable J ν → Integrable M ν → Integrable N ν → Integrable L ν → Integrable K ν →
    (∀ᵐ z ∂ν, N z - (M z + M (-z)) / 2 + L z ≤ J z + K z) →
    (∫ z, N z ∂ν) - (∫ z, M z ∂ν) + (∫ z, L z ∂ν) ≤ (∫ z, J z ∂ν) + ∫ z, K z ∂ν := by
  intro ν hj hm hn hl hk h
  have hr := self_angular_reflect a
  have hm' : Integrable (fun z => M (-z)) ν := hr.integrable_comp_of_integrable hm
  have he : (∫ z, M (-z) ∂ν) = ∫ z, M z ∂ν :=
    hr.integral_comp (MeasurableEquiv.neg ℝ).measurableEmbedding M
  let A := fun z => (M z + M (-z)) / 2
  obtain ⟨ia, ea⟩ : Integrable A ν ∧ (∫ z, A z ∂ν) = ∫ z, M z ∂ν :=
    self_pair_mean hm hm' rfl he (ae_of_all _ fun _ => by unfold A; ring)
  have hi : Integrable (fun z => N z - A z) ν := hn.sub ia
  rw [← ea, ← integral_sub hn ia, ← integral_add hi hl, ← integral_add hj hk]
  exact integral_mono_ae (hi.add hl) (hj.add hk) h

end HarmonicMap
