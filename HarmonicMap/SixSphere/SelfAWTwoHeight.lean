module

public import HarmonicMap.SixSphere.SelfPairIntegral
import HarmonicMap.SixSphere.SelfAngularReflect
import HarmonicMap.SixSphere.SelfAngularPoles
import Mathlib.MeasureTheory.Group.MeasurableEquiv
import Mathlib.Tactic.Ring

/-!
# Integrating the two-height estimate

III.4C.3 of `main.tex`. Reflection preserves the height law,
so the average of the signed interactions has the same integral
as the original one.
-/

open MeasureTheory Set
open scoped RealInnerProductSpace

public section

namespace HarmonicMap

local notation "𝔼" => EuclideanSpace ℝ (Fin 7)
local notation "𝕊" => Metric.sphere (0 : 𝔼) 1
local notation "μ" => sphereMeasure 𝔼

/-- Transfer a two-height bound to the integral, keeping the two reserves separate. -/
theorem self_aw_two_height (a : 𝔼) (ha : ‖a‖ = 1) {P H G : ℝ → ℝ}
    (hb : ∀ z, z ^ 2 ≤ 1 → |(P z + P (-z)) / 2| ≤ H z + G z) :
    let ν := (μ).map (fun ξ : 𝕊 => (⟪(ξ : 𝔼), a⟫ : ℝ))
    Integrable P ν → Integrable H ν → Integrable G ν →
    |∫ z, P z ∂ν| ≤ (∫ z, H z ∂ν) + ∫ z, G z ∂ν := by
  intro ν ip ih ig
  have hν : MeasurePreserving (fun z : ℝ => -z) ν ν := self_angular_reflect a
  have ir : Integrable (fun z => P (-z)) ν := hν.integrable_comp_of_integrable ip
  have hr : (∫ z, P (-z) ∂ν) = ∫ z, P z ∂ν :=
    hν.integral_comp (MeasurableEquiv.neg ℝ).measurableEmbedding P
  let F := fun z => (P z + P (-z)) / 2
  obtain ⟨iF, hF⟩ := self_pair_mean (H := F) ip ir rfl hr
    (ae_of_all _ fun z => by unfold F; ring)
  rw [← hF, ← integral_add ih ig]
  apply (abs_integral_le_integral_abs).trans
  apply integral_mono_ae iF.abs (ih.add ig)
  filter_upwards [(self_angular_poles a ha).1] with z hz
  exact hb z (sub_pos.mp hz).le

end HarmonicMap
