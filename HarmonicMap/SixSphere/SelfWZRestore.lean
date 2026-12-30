module

public import HarmonicMap.SixSphere.SelfPairIntegral
import HarmonicMap.SixSphere.SelfAngularReflect
import Mathlib.MeasureTheory.Group.MeasurableEquiv
import Mathlib.Tactic.Ring

/-!
# Restoring the signed pairing from its height average

III.4G.4 of `main.tex`. Reflection preserves the integral of the
raw pairing when recombining (4C.3)–(4C.5) with (WH6).
-/

open MeasureTheory Metric
open scoped RealInnerProductSpace

public section

namespace HarmonicMap

local notation "𝔼" => EuclideanSpace ℝ (Fin 7)
local notation "𝕊" => sphere (0 : 𝔼) 1
local notation "μ" => sphereMeasure 𝔼

/-- Integrating the paired identity recovers the original signed term. -/
theorem self_wz_restore (n : 𝔼) {T L I A D : ℝ → ℝ} :
    let ν := (μ).map (fun ξ : 𝕊 => (⟪(ξ : 𝔼), n⟫ : ℝ))
    Integrable T ν → Integrable L ν → Integrable I ν → Integrable A ν → Integrable D ν →
    (∀ᵐ z ∂ν, (T z + T (-z)) / 2 + L z = I z + A z + D z) →
    (∫ z, T z ∂ν) + (∫ z, L z ∂ν) = (∫ z, I z ∂ν) + (∫ z, A z ∂ν) + ∫ z, D z ∂ν := by
  intro ν ht hl hi ha hd h
  have hr := self_angular_reflect n
  have ht' : Integrable (fun z => T (-z)) ν := hr.integrable_comp_of_integrable ht
  have he : (∫ z, T (-z) ∂ν) = ∫ z, T z ∂ν :=
    hr.integral_comp (MeasurableEquiv.neg ℝ).measurableEmbedding T
  let M := fun z => (T z + T (-z)) / 2
  obtain ⟨hm, em⟩ : Integrable M ν ∧ (∫ z, M z ∂ν) = ∫ z, T z ∂ν :=
    self_pair_mean ht ht' rfl he (ae_of_all _ fun _ => by unfold M; ring)
  have hia : Integrable (fun z => I z + A z) ν := hi.add ha
  rw [← em, ← integral_add hm hl, ← integral_add hi ha, ← integral_add hia hd]
  exact integral_congr_ae h

end HarmonicMap
