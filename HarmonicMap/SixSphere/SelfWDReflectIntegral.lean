module

public import HarmonicMap.SixSphere.SelfPairIntegral
import HarmonicMap.SixSphere.SelfAngularReflect
import Mathlib.MeasureTheory.Group.MeasurableEquiv
import Mathlib.Tactic.Ring

/-!
# Integrating adjacent pairings at opposite heights

III.4E.4 of `main.tex`. The signed pairing is estimated only
after averaging at opposite heights. Reflection invariance
recovers the original integral.
-/

open MeasureTheory Metric
open scoped RealInnerProductSpace

public section

namespace HarmonicMap

local notation "𝔼" => EuclideanSpace ℝ (Fin 7)
local notation "𝕊" => sphere (0 : 𝔼) 1
local notation "μ" => sphereMeasure 𝔼

private theorem wd_reflection {ν : Measure ℝ} (hn : MeasurePreserving (fun z : ℝ => -z) ν ν)
    {T : ℝ → ℝ} (ht : Integrable T ν) :
    Integrable (fun z => (T z + T (-z)) / 2) ν ∧
      (∫ z, (T z + T (-z)) / 2 ∂ν) = ∫ z, T z ∂ν := by
  have hr : Integrable (fun z => T (-z)) ν := hn.integrable_comp_of_integrable ht
  have htr : (∫ z, T (-z) ∂ν) = ∫ z, T z ∂ν :=
    hn.integral_comp (MeasurableEquiv.neg ℝ).measurableEmbedding T
  exact self_pair_mean ht hr rfl htr (ae_of_all _ fun _ => by ring)

/-- Integration of the two reflected costs with the unaveraged parity terms. -/
theorem self_wd_reflect_integral (a : 𝔼) {T H L R : ℝ → ℝ} :
    let ν := (μ).map (fun ξ : 𝕊 => (⟪(ξ : 𝔼), a⟫ : ℝ))
    Integrable T ν → Integrable H ν → Integrable L ν → Integrable R ν →
    (∀ᵐ z ∂ν, |(T z + T (-z)) / 2| + L z ≤ R z + (H z + H (-z)) / 2) →
    |∫ z, T z ∂ν| + (∫ z, L z ∂ν) ≤ (∫ z, R z ∂ν) + ∫ z, H z ∂ν := by
  intro ν ht hh hl hr h
  let T' := fun z => (T z + T (-z)) / 2
  let H' := fun z => (H z + H (-z)) / 2
  have hn : MeasurePreserving (fun z : ℝ => -z) ν ν := self_angular_reflect a
  obtain ⟨it, et⟩ := wd_reflection hn ht
  obtain ⟨ih, eh⟩ := wd_reflection hn hh
  have ha : Integrable (fun z => |T' z|) ν := it.abs
  have hk : (∫ z, |T' z| + L z ∂ν) ≤ ∫ z, R z + H' z ∂ν :=
    integral_mono_ae (ha.add hl) (hr.add ih) h
  rw [integral_add ha hl, integral_add hr (show Integrable H' ν from ih)] at hk
  rw [← et, ← eh]
  exact le_trans (add_le_add_left abs_integral_le_integral_abs _) hk

end HarmonicMap
