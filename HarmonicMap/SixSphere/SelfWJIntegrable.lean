module

public import HarmonicMap.SixSphere.SelfSignedLaw
import Mathlib.Tactic.Positivity

/-!
# Integrability of the weak angular coefficients

III.4E.1, `main.tex` lines 15108–15155. The height density absorbs
the reciprocal squared radius and leaves a continuous integrand.
-/

open MeasureTheory Set
open scoped RealInnerProductSpace

public section

namespace HarmonicMap

local notation "𝔼" => EuclideanSpace ℝ (Fin 7)
local notation "𝕊" => Metric.sphere (0 : 𝔼) 1
local notation "μ" => sphereMeasure 𝔼

/-- A coefficient with a simple pole in the squared radius may have either sign. -/
theorem self_wj_integrable (a : 𝔼) (ha : ‖a‖ = 1) {A G : ℝ → ℝ}
    (hA : Continuous A) (hG : ContinuousOn G (Icc (-1) 1)) (c : ℝ) :
    let ν := (μ).map (fun ξ : 𝕊 => (⟪(ξ : 𝔼), a⟫ : ℝ))
    Integrable (fun t => (A t + c / (1 - t ^ 2)) * G t) ν := by
  dsimp only
  have hs : Continuous fun t : ℝ => 1 - t ^ 2 := continuous_const.sub (continuous_id.pow 2)
  have hρ : Continuous fun t : ℝ => (15 / 16 : ℝ) * (1 - t ^ 2) ^ 2 :=
    continuous_const.mul (hs.pow 2)
  rw [self_signed_law a ha, integrable_withDensity_iff_integrable_smul'
    hρ.measurable.ennreal_ofReal (Filter.Eventually.of_forall fun _ => ENNReal.ofReal_lt_top)]
  have hi : Integrable (fun t => (1 - t ^ 2) * ((1 - t ^ 2) * A t + c) * G t)
      (volume.restrict (Ioc (-1 : ℝ) 1)) :=
    ((hs.mul ((hs.mul hA).add continuous_const)).continuousOn.mul hG).integrableOn_Icc.mono_set
      Ioc_subset_Icc_self
  refine (hi.const_mul (15 / 16 : ℝ)).congr (Filter.Eventually.of_forall fun t => ?_)
  change 15 / 16 * ((1 - t ^ 2) * ((1 - t ^ 2) * A t + c) * G t) =
    (ENNReal.ofReal (15 / 16 * (1 - t ^ 2) ^ 2)).toReal * ((A t + c / (1 - t ^ 2)) * G t)
  have h : (1 - t ^ 2) ^ 2 * (A t + c / (1 - t ^ 2)) = (1 - t ^ 2) * ((1 - t ^ 2) * A t + c) := by
    by_cases ht : 1 - t ^ 2 = 0
    · simp [ht]
    · rw [sq (1 - t ^ 2), mul_assoc, mul_add, mul_div_cancel₀ _ ht]
  rw [ENNReal.toReal_ofReal (by positivity), mul_assoc (15 / 16 : ℝ) ((1 - t ^ 2) ^ 2),
    ← mul_assoc ((1 - t ^ 2) ^ 2), h]

end HarmonicMap
