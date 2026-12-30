module

public import HarmonicMap.SixSphere.SelfPairIntegral
import HarmonicMap.SixSphere.SelfAngularPoles
import HarmonicMap.SixSphere.SelfAngularAffine
import Mathlib.Tactic.Linarith

/-!
# Vector-valued integrals in the signed height law

III.4D.1–3 of `main.tex`. The compact height interval supports
the measure. This allows integration of the strong averages
and their continuous multiples.
-/

open MeasureTheory Metric Set
open scoped RealInnerProductSpace

public section

namespace HarmonicMap

local notation "𝔼" => EuclideanSpace ℝ (Fin 7)
local notation "𝕊" => sphere (0 : 𝔼) 1
local notation "μ" => sphereMeasure 𝔼

/-- Integrability of a continuous vector profile on the closed height interval. -/
theorem self_xo_integrable {E : Type*} [NormedAddCommGroup E]
    (a : 𝔼) (ha : ‖a‖ = 1) {f : ℝ → E} (hf : ContinuousOn f (Icc (-1) 1)) :
    Integrable f ((μ).map (fun ξ : 𝕊 => (⟪(ξ : 𝔼), a⟫ : ℝ))) := by
  let ν := (μ).map (fun ξ : 𝕊 => (⟪(ξ : 𝔼), a⟫ : ℝ))
  have : IsProbabilityMeasure ν := (self_angular_zonal a ha).1
  have hs : ∀ᵐ t ∂ν, t ∈ Icc (-1 : ℝ) 1 := by
    filter_upwards [(self_angular_poles a ha).1] with t ht
    exact ⟨by nlinarith, by nlinarith⟩
  have hi := (hf.integrableOn_compact («μ» := ν) isCompact_Icc).integrable
  rwa [Measure.restrict_eq_self_of_ae_mem hs] at hi

end HarmonicMap
