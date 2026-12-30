module

public import HarmonicMap.SixSphere.SelfAngularAffine
public import HarmonicMap.SixSphere.SelfPairIntegral
import HarmonicMap.SixSphere.SelfAngularPoles
import HarmonicMap.SixSphere.SelfRadialReference
public import Mathlib.MeasureTheory.Function.L2Space
import Mathlib.Tactic.Linarith

/-!
# First two radius moments for the even gaps

III.2D.1, `main.tex` lines 11567–11586. The coefficient loss in
both changes of mean is the square of the first radius moment
divided by its second moment.
-/

open MeasureTheory Set
open scoped RealInnerProductSpace

public section

namespace HarmonicMap

local notation "𝔼" => EuclideanSpace ℝ (Fin 7)
local notation "𝕊" => Metric.sphere (0 : 𝔼) 1
local notation "μ" => sphereMeasure 𝔼

/-- A continuous profile on the height interval is square integrable. -/
theorem self_gap_mem (a : 𝔼) (ha : ‖a‖ = 1) {f : ℝ → ℝ}
    (hf : ContinuousOn f (Icc (-1) 1)) :
    MemLp f 2 ((μ).map (fun ξ : 𝕊 => (⟪(ξ : 𝔼), a⟫ : ℝ))) :=
  (memLp_two_iff_integrable_sq (self_pair_integrable a ha hf).aestronglyMeasurable).2
    (self_pair_integrable a ha (hf.pow 2))

/-- The normalized height law integrates the radius to M_* and its square to 6/7. -/
theorem self_gap_radius (a : 𝔼) (ha : ‖a‖ = 1) :
    let ν := (μ).map (fun ξ : 𝕊 => (⟪(ξ : 𝔼), a⟫ : ℝ))
    let r := fun t : ℝ => Real.sqrt (1 - t ^ 2)
    (∫ t, r t ∂ν) = 75 * Real.pi / 256 ∧ (∫ t, r t ^ 2 ∂ν) = 6 / 7 ∧
      (∀ᵐ t ∂ν, r t ^ 2 = 1 - t ^ 2) := by
  intro ν r
  have cz : Continuous (fun ξ : 𝕊 => (⟪(ξ : 𝔼), a⟫ : ℝ)) :=
    continuous_subtype_val.inner continuous_const
  have cr : Continuous r := (continuous_const.sub (continuous_id.pow 2)).sqrt
  have hs : ∀ᵐ t ∂ν, r t ^ 2 = 1 - t ^ 2 :=
    (self_angular_poles a ha).1.mono fun _ h => Real.sq_sqrt h.le
  refine ⟨(integral_map cz.aemeasurable cr.aestronglyMeasurable).trans
    (self_radial_reference a ha), ?_, hs⟩
  obtain ⟨hp, hq, _, hz, _⟩ := self_angular_zonal a ha
  have : IsProbabilityMeasure ν := hp
  have he : (fun t => r t ^ 2) =ᵐ[ν] fun t => 6 / 7 - (t ^ 2 - 1 / 7) := by
    filter_upwards [hs] with t ht
    rw [ht]
    ring
  rw [integral_congr_ae he, integral_sub (integrable_const _) hq, hz]
  simp

end HarmonicMap
