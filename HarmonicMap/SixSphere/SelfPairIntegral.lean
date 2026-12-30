module

public import HarmonicMap.SixSphere.SelfSignedLaw
import HarmonicMap.SixSphere.SelfAngularPoles
import HarmonicMap.SixSphere.SelfAngularAffine
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Integrating a change of radial derivative

III.2C.4, `main.tex` lines 11444–11482. The height law assigns
zero mass to the equator. The derivative transfers are therefore
valid when the parity correction is defined only off the equator.
-/

open MeasureTheory Set
open scoped RealInnerProductSpace

public section

namespace HarmonicMap

local notation "𝔼" => EuclideanSpace ℝ (Fin 7)
local notation "𝕊" => Metric.sphere (0 : 𝔼) 1
local notation "μ" => sphereMeasure 𝔼

/-- The signed height is nonzero almost everywhere. -/
theorem self_pair_ae (a : 𝔼) (ha : ‖a‖ = 1) :
    ∀ᵐ t ∂(μ).map (fun ξ : 𝕊 => (⟪(ξ : 𝔼), a⟫ : ℝ)), t ≠ 0 := by
  rw [self_signed_law a ha]
  refine Filter.Eventually.filter_mono (withDensity_absolutelyContinuous _ _).ae_le ?_
  rw [ae_iff]
  simp

/-- Closed-interval continuity suffices for the signed height law. -/
theorem self_pair_integrable (a : 𝔼) (ha : ‖a‖ = 1) {f : ℝ → ℝ}
    (hf : ContinuousOn f (Icc (-1) 1)) :
    Integrable f ((μ).map (fun ξ : 𝕊 => (⟪(ξ : 𝔼), a⟫ : ℝ))) := by
  let ν := (μ).map (fun ξ : 𝕊 => (⟪(ξ : 𝔼), a⟫ : ℝ))
  have : IsProbabilityMeasure ν := (self_angular_zonal a ha).1
  have hs : ∀ᵐ t ∂ν, t ∈ Icc (-1 : ℝ) 1 := by
    filter_upwards [(self_angular_poles a ha).1] with t ht
    exact ⟨by nlinarith, by nlinarith⟩
  have hi := (hf.integrableOn_compact («μ» := ν) isCompact_Icc).integrable
  rwa [Measure.restrict_eq_self_of_ae_mem hs] at hi

/-- Adding twice the divergence preserves the integral. -/
theorem self_pair_transfer {ν : Measure ℝ} {F V G : ℝ → ℝ} (hF : Integrable F ν)
    (hV : Integrable V ν) (hz : (∫ t, V t ∂ν) = 0)
    (he : ∀ᵐ t ∂ν, G t = F t + 2 * V t) :
    Integrable G ν ∧ (∫ t, G t ∂ν) = ∫ t, F t ∂ν := by
  have he' : G =ᵐ[ν] fun t => F t + 2 * V t := he
  refine ⟨(hF.add (hV.const_mul 2)).congr he'.symm, ?_⟩
  rw [integral_congr_ae he', integral_add hF (hV.const_mul 2), integral_const_mul, hz,
    mul_zero, add_zero]

/-- Taking the symmetric average preserves the common integral. -/
theorem self_pair_mean {ν : Measure ℝ} {F G H : ℝ → ℝ} {I : ℝ}
    (hF : Integrable F ν) (hG : Integrable G ν)
    (hf : (∫ t, F t ∂ν) = I) (hg : (∫ t, G t ∂ν) = I)
    (he : ∀ᵐ t ∂ν, 2 * H t = F t + G t) :
    Integrable H ν ∧ (∫ t, H t ∂ν) = I := by
  have h : H =ᵐ[ν] fun t => (1 / 2 : ℝ) * (F t + G t) := by
    filter_upwards [he] with t ht
    linarith only [ht]
  refine ⟨((hF.add hG).const_mul (1 / 2 : ℝ)).congr h.symm, ?_⟩
  rw [integral_congr_ae h, integral_const_mul, integral_add hF hG, hf, hg]
  ring

end HarmonicMap
