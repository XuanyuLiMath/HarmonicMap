module

public import HarmonicMap.SixSphere.SelfAngularPowers
import Mathlib.Tactic.Linarith

/-!
# Control at the two poles of an angular frame

III.2A.1–2, `main.tex` lines 10425–10445 and 10594–10602. The height law
excludes the endpoints almost everywhere, and the radial power of order
`-1` controls continuous numerators divided by the radius.
-/

open MeasureTheory Metric Set
open scoped RealInnerProductSpace

public section

namespace HarmonicMap

local notation "𝔼" => EuclideanSpace ℝ (Fin 7)
local notation "𝕊" => sphere (0 : 𝔼) 1
local notation "μ" => sphereMeasure 𝔼

/-- The squared radius is positive almost everywhere for both measures.
Continuous functions divided by the radius remain integrable. -/
theorem self_angular_poles (a : 𝔼) (ha : ‖a‖ = 1) :
    let z := fun ξ : 𝕊 => (⟪(ξ : 𝔼), a⟫ : ℝ)
    let ν := (sphereMeasure 𝔼).map z
    (∀ᵐ t ∂ν, 0 < 1 - t ^ 2) ∧ (∀ᵐ ξ ∂μ, 0 < 1 - z ξ ^ 2) ∧
      ∀ f : 𝕊 → ℝ, Continuous f → Integrable (fun ξ => f ξ / Real.sqrt (1 - z ξ ^ 2)) μ := by
  intro z ν
  have hz : Measurable z := (continuous_subtype_val.inner continuous_const).measurable
  have hp : ∀ᵐ t ∂ν, 0 < 1 - t ^ 2 := by
    unfold ν z
    rw [self_signed_law a ha]
    refine Filter.Eventually.filter_mono (withDensity_absolutelyContinuous _ _).ae_le ?_
    rw [← Measure.restrict_congr_set Ioo_ae_eq_Ioc]
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with t ht
    linarith only [mul_pos (sub_pos.mpr ht.2) (sub_pos.mpr ht.1)]
  refine ⟨hp, ae_of_ae_map hz.aemeasurable hp, ?_⟩
  intro f hf
  have : CompactSpace 𝕊 := isCompact_iff_compactSpace.mp (isCompact_sphere 0 1)
  obtain ⟨C, hC⟩ := isCompact_univ.exists_bound_of_continuousOn hf.continuousOn
  have hi := (self_angular_powers a ha (by norm_num : (-6 : ℝ) < -1)).1
  simpa only [Real.rpow_neg_one, div_eq_mul_inv, z] using
    hi.bdd_mul hf.aestronglyMeasurable (Filter.Eventually.of_forall fun ξ => hC ξ (mem_univ ξ))

end HarmonicMap
