module

public import HarmonicMap.Sphere.Measure
import HarmonicMap.Sphere.Isometry
import Mathlib.MeasureTheory.Measure.HasOuterApproxClosed

/-!
# Reflection of the height marginal

III.2A.1, `main.tex` lines 10467–10500. The antipodal isometry negates
the height and preserves spherical probability.
-/

open MeasureTheory Metric
open scoped RealInnerProductSpace

public section

namespace HarmonicMap

local notation "𝔼" => EuclideanSpace ℝ (Fin 7)
local notation "𝕊" => sphere (0 : 𝔼) 1
local notation "μ" => sphereMeasure 𝔼

/-- Negation preserves the distribution of height along any axis. -/
theorem self_angular_reflect (a : 𝔼) :
    let ν := (μ).map (fun ξ : 𝕊 => (⟪(ξ : 𝔼), a⟫ : ℝ))
    MeasurePreserving (fun z : ℝ => -z) ν ν := by
  intro ν
  have hm : Measurable fun ξ : 𝕊 => (⟪(ξ : 𝔼), a⟫ : ℝ) :=
    (continuous_subtype_val.inner continuous_const).measurable
  have hn : Measurable fun z : ℝ => -z := continuous_neg.measurable
  refine ⟨hn, ?_⟩
  unfold ν
  rw [Measure.map_map hn hm]
  apply ext_of_forall_integral_eq_of_IsFiniteMeasure
  intro g
  rw [integral_map_of_stronglyMeasurable (hn.comp hm) g.continuous.stronglyMeasurable,
    integral_map_of_stronglyMeasurable hm g.continuous.stronglyMeasurable]
  have he := sphere_integral_comp_isometry (d := 6) (LinearIsometryEquiv.neg ℝ (E := 𝔼))
    (fun x => g ⟪x, a⟫)
  simpa only [Function.comp_apply, LinearIsometryEquiv.coe_neg, inner_neg_left] using he

end HarmonicMap
