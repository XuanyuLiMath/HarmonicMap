module

public import HarmonicMap.SixSphere.SelfGapRadius
import HarmonicMap.SixSphere.SelfAngularPoles
import HarmonicMap.SixSphere.SelfTrialRadial

/-!
# Radius moments for the two even projections

III.2D.2, `main.tex` lines 11620–11653. Multiplication by the radius
turns the weighted projection onto 1 and the inverse squared radius
into the ordinary projection onto the radius and its reciprocal.
-/

open MeasureTheory
open scoped RealInnerProductSpace

public section

namespace HarmonicMap

local notation "𝔼" => EuclideanSpace ℝ (Fin 7)
local notation "𝕊" => Metric.sphere (0 : 𝔼) 1
local notation "μ" => sphereMeasure 𝔼

/-- The radius and its reciprocal are square integrable in the height law.
Their first and second moments determine the weighted projection and its error. -/
theorem self_even_radius (a : 𝔼) (ha : ‖a‖ = 1) :
    let ν := (μ).map (fun ξ : 𝕊 => (⟪(ξ : 𝔼), a⟫ : ℝ))
    let s := fun t : ℝ => 1 - t ^ 2
    let r := fun t => Real.sqrt (s t)
    let y := fun t => (r t)⁻¹
    let M := 75 * Real.pi / 256
    MemLp r 2 ν ∧ MemLp y 2 ν ∧
      (∫ t, r t ∂ν) = M ∧ (∫ t, y t ∂ν) = 6 / 5 * M ∧
      (∫ t, r t ^ 2 ∂ν) = 6 / 7 ∧ (∫ t, y t ^ 2 ∂ν) = 5 / 4 ∧
      (∀ᵐ t ∂ν, r t ^ 2 = s t ∧ r t * y t = 1) := by
  intro ν s r y M
  let z := fun ξ : 𝕊 => (⟪(ξ : 𝔼), a⟫ : ℝ)
  have hz : AEMeasurable z μ := (continuous_subtype_val.inner continuous_const).aemeasurable
  have cr : Continuous r := (continuous_const.sub (continuous_id.pow 2)).sqrt
  have hy : Measurable y := cr.measurable.inv
  have hy₂ : Measurable (fun t => y t ^ 2) := hy.pow_const 2
  have hneg (x : ℝ) : x ^ (-2 : ℝ) = x⁻¹ ^ 2 := by
    rw [Real.rpow_neg_ofNat, zpow_neg, zpow_ofNat, inv_pow]
  obtain ⟨hr, hr₂, hs⟩ := self_gap_radius a ha
  obtain ⟨_, _, hi₂, hi, _⟩ := self_trial_radial a ha
  refine ⟨self_gap_mem a ha cr.continuousOn, ?_, hr, ?_, hr₂, ?_, ?_⟩
  · apply (memLp_two_iff_integrable_sq hy.aestronglyMeasurable).2
    apply (integrable_map_measure hy₂.aestronglyMeasurable hz).mpr
    simpa only [hneg, Function.comp_def, y, r, s, z] using
      (self_angular_powers a ha (by norm_num : (-6 : ℝ) < -2)).1
  · refine (integral_map hz hy.aestronglyMeasurable).trans ?_
    simpa only [Real.rpow_neg_one, y, r, s, z, M] using hi
  · refine (integral_map hz hy₂.aestronglyMeasurable).trans ?_
    simpa only [hneg, y, r, s, z] using hi₂
  · filter_upwards [hs, (self_angular_poles a ha).1] with t ht hp
    exact ⟨ht, mul_inv_cancel₀ (Real.sqrt_pos.mpr hp).ne'⟩

end HarmonicMap
