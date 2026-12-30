module

public import HarmonicMap.SixSphere.SelfAngularLaw
public import HarmonicMap.SixSphere.SelfAngularProjection
import HarmonicMap.SixSphere.SelfG17Zonal
import Mathlib.MeasureTheory.Integral.Prod

/-!
# The zonal quadratic on the height law

III.2A.1, `main.tex` lines 10495–10516. The centered square of the height has mean zero and mean
square `4 / 147` with respect to the law of the height.
-/

open MeasureTheory Metric
open scoped RealInnerProductSpace

public section

namespace HarmonicMap

local notation "𝔼" => EuclideanSpace ℝ (Fin (6 + 1))
local notation "𝔽" => EuclideanSpace ℝ (Fin (5 + 1))
local notation "𝕊" => sphere (0 : 𝔼) 1
local notation "𝕋" => sphere (0 : 𝔽) 1
local notation "μ" => sphereMeasure 𝔼
local notation "σ" => sphereMeasure 𝔽

/-- The mean and squared norm of the centered squared height in its own law. -/
theorem self_angular_zonal (a : 𝔼) (ha : ‖a‖ = 1) :
    let ν := (μ).map (fun ξ : 𝕊 => (⟪(ξ : 𝔼), a⟫ : ℝ))
    let q := fun z : ℝ => z ^ 2 - 1 / 7
    IsProbabilityMeasure ν ∧ Integrable q ν ∧ Integrable (fun z => q z * q z) ν ∧
      (∫ z, q z ∂ν) = 0 ∧ (∫ z, q z * q z ∂ν) = 4 / 147 := by
  intro ν q
  let Z := fun ξ : 𝕊 => (⟪(ξ : 𝔼), a⟫ : ℝ)
  have cz : Continuous Z := continuous_subtype_val.inner continuous_const
  have cq : Continuous q := (continuous_id.pow 2).sub continuous_const
  have hZ : AEMeasurable Z μ := cz.aemeasurable
  refine ⟨(Measure.isProbabilityMeasure_map_iff hZ).mpr inferInstance,
    (integrable_map_measure cq.aestronglyMeasurable hZ).mpr
      (integrable_sphere_of_continuous 6 _ (cq.comp cz)),
    (integrable_map_measure (cq.mul cq).aestronglyMeasurable hZ).mpr
      (integrable_sphere_of_continuous 6 _ ((cq.mul cq).comp cz)), ?_, ?_⟩
  · rw [integral_map hZ cq.aestronglyMeasurable]
    have hi : Integrable (fun ξ : 𝕊 => Z ξ ^ 2) μ :=
      integrable_sphere_of_continuous 6 _ (cz.pow 2)
    unfold q
    rw [integral_sub hi (integrable_const _), integral_const, probReal_univ, one_smul]
    simp only [Z, sq, sphere_inner_moment, real_inner_self_eq_norm_sq, ha]
    norm_num
  · exact (integral_map hZ (cq.mul cq).aestronglyMeasurable).trans (self_zonal_norm a ha)

end HarmonicMap
