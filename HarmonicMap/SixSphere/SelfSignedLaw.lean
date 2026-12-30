module

public import HarmonicMap.SixSphere.SelfSignedHeight
import Mathlib.MeasureTheory.Measure.HasOuterApproxClosed
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap

/-!
# The law of signed height

III.2A.1, `main.tex` lines 10425–10445. Bounded continuous tests determine
the height measure. Identifying it with the weighted interval measure
allows measurable tests without a continuity or boundedness hypothesis.
-/

open MeasureTheory Metric
open scoped RealInnerProductSpace

public section

namespace HarmonicMap

local notation "𝔼" => EuclideanSpace ℝ (Fin 7)
local notation "𝕊" => sphere (0 : 𝔼) 1
local notation "μ" => sphereMeasure 𝔼

private theorem signed_height_measurable (a : 𝔼) :
    Measurable fun ξ : 𝕊 => (⟪(ξ : 𝔼), a⟫ : ℝ) :=
  (continuous_subtype_val.inner continuous_const).measurable

private theorem signed_density_continuous :
    Continuous fun z : ℝ => (15 / 16 : ℝ) * (1 - z ^ 2) ^ 2 :=
  continuous_const.mul ((continuous_const.sub (continuous_id.pow 2)).pow 2)

/-- Integrating against the height density gives the weighted interval integral. -/
theorem self_signed_density (g : ℝ → ℝ) :
    (∫ z, g z ∂(volume.restrict (Set.Ioc (-1 : ℝ) 1)).withDensity
      (fun z => ENNReal.ofReal ((15 / 16 : ℝ) * (1 - z ^ 2) ^ 2))) =
      (15 / 16 : ℝ) * ∫ z in (-1 : ℝ)..1, (1 - z ^ 2) ^ 2 * g z := by
  rw [integral_withDensity_eq_integral_toReal_smul
    signed_density_continuous.measurable.ennreal_ofReal
    (Filter.Eventually.of_forall fun _ => ENNReal.ofReal_lt_top),
    intervalIntegral.integral_of_le (by norm_num : (-1 : ℝ) ≤ 1), ← integral_const_mul]
  refine integral_congr_ae (Filter.Eventually.of_forall fun z => ?_)
  change (ENNReal.ofReal ((15 / 16 : ℝ) * (1 - z ^ 2) ^ 2)).toReal * g z =
    15 / 16 * ((1 - z ^ 2) ^ 2 * g z)
  rw [ENNReal.toReal_ofReal (by positivity), mul_assoc]

/-- The signed-height pushforward of the probability measure on the six-sphere. -/
theorem self_signed_law (a : 𝔼) (ha : ‖a‖ = 1) :
    (sphereMeasure 𝔼).map (fun ξ : 𝕊 => (⟪(ξ : 𝔼), a⟫ : ℝ)) =
      (volume.restrict (Set.Ioc (-1 : ℝ) 1)).withDensity
        (fun z => ENNReal.ofReal ((15 / 16 : ℝ) * (1 - z ^ 2) ^ 2)) := by
  have hi : Integrable (fun z : ℝ => (15 / 16 : ℝ) * (1 - z ^ 2) ^ 2)
      (volume.restrict (Set.Ioc (-1 : ℝ) 1)) := signed_density_continuous.integrableOn_Ioc
  have := isFiniteMeasure_withDensity_ofReal hi.2
  apply ext_of_forall_integral_eq_of_IsFiniteMeasure
  intro g
  rw [integral_map_of_stronglyMeasurable (signed_height_measurable a)
    g.continuous.stronglyMeasurable, self_signed_density]
  exact self_signed_height a ha g g.continuous.continuousOn

/-- Height integration for arbitrary measurable real tests, including unbounded ones. -/
theorem self_signed_height_measurable (a : 𝔼) (ha : ‖a‖ = 1) (g : ℝ → ℝ)
    (hg : Measurable g) :
    (∫ ξ, g ⟪(ξ : 𝔼), a⟫ ∂μ) =
      (15 / 16 : ℝ) * ∫ z in (-1 : ℝ)..1, (1 - z ^ 2) ^ 2 * g z := by
  rw [← integral_map_of_stronglyMeasurable (signed_height_measurable a) hg.stronglyMeasurable,
    self_signed_law a ha, self_signed_density]

end HarmonicMap
