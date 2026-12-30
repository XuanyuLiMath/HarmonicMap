module

public import HarmonicMap.SixSphere.SelfOCVariance
import HarmonicMap.SixSphere.SelfXOIntegrable
import HarmonicMap.SixSphere.SelfAngularPoles
import Mathlib.MeasureTheory.Function.L2Space
import Mathlib.Tactic.Ring

/-!
# Orthogonal projection onto height divided by radius

III.5D.3 of `main.tex`. The squared multiplier in the variance estimate
is the density of the normalized projection. Pairing the vector moment
with itself gives the mass removed by this projection.
-/

open MeasureTheory Set
open scoped RealInnerProductSpace

public section

namespace HarmonicMap

local notation "𝔼" => EuclideanSpace ℝ (Fin 7)
local notation "𝕊" => Metric.sphere (0 : 𝔼) 1
local notation "μ" => sphereMeasure 𝔼

/-- The normalized odd projection and its orthogonal remainder split the squared mass. -/
theorem self_oc_projection (a : 𝔼) (ha : ‖a‖ = 1)
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
    {Y : ℝ → E} (hy : ContinuousOn Y (Icc (-1) 1)) :
    let ν := (μ).map (fun ξ : 𝕊 => (⟪(ξ : 𝔼), a⟫ : ℝ))
    let W := fun z : ℝ => 2 * z / Real.sqrt (1 - z ^ 2)
    let d := ∫ z, W z • Y z ∂ν
    let R := fun z => Y z - W z • d
    MemLp W 2 ν ∧ (∫ z, W z ^ 2 ∂ν) = 1 ∧ MemLp R 2 ν ∧
      (∫ z, ‖Y z‖ ^ 2 ∂ν) = ‖d‖ ^ 2 + ∫ z, ‖R z‖ ^ 2 ∂ν := by
  intro ν W d R
  have he : (fun z => W z ^ 2) =ᵐ[ν] fun z => 4 * z ^ 2 / (1 - z ^ 2) := by
    filter_upwards [(self_angular_poles a ha).1] with z hz
    unfold W
    rw [div_pow, Real.sq_sqrt hz.le]
    ring
  obtain ⟨iw, hw, -⟩ := self_oc_moments a ha
  have iW : Integrable (fun z => W z ^ 2) ν := iw.congr he.symm
  have hW : (∫ z, W z ^ 2 ∂ν) = 1 := (integral_congr_ae he).trans hw
  have mw : Measurable W := (measurable_const.mul measurable_id).div
    (continuous_const.sub (continuous_id.pow 2)).sqrt.measurable
  have mW := (memLp_two_iff_integrable_sq mw.aestronglyMeasurable).mpr iW
  have iY : Integrable (fun z => ‖Y z‖ ^ 2) ν := self_pair_integrable a ha (hy.norm.pow 2)
  have mY : MemLp Y 2 ν :=
    (memLp_two_iff_integrable_sq_norm (self_xo_integrable a ha hy).aestronglyMeasurable).mpr iY
  have md : MemLp (fun z => W z • d) 2 ν := mW.smul (memLp_top_const d)
  refine ⟨mW, hW, mY.sub md, ?_⟩
  have hi : Integrable (fun z => W z • Y z) ν :=
    memLp_one_iff_integrable.mp (mW.smul mY)
  have ip : Integrable (fun z => 2 * ⟪d, W z • Y z⟫) ν :=
    (hi.const_inner (𝕜 := ℝ) d).const_mul 2
  have hp : (∫ z, ⟪d, W z • Y z⟫ ∂ν) = ‖d‖ ^ 2 :=
    (integral_inner hi d).trans (real_inner_self_eq_norm_sq d)
  have hR (z : ℝ) : ‖R z‖ ^ 2 =
      ‖Y z‖ ^ 2 - 2 * ⟪d, W z • Y z⟫ + W z ^ 2 * ‖d‖ ^ 2 := by
    unfold R
    rw [norm_sub_sq_real, norm_smul, mul_pow, Real.norm_eq_abs, sq_abs,
      real_inner_smul_right, real_inner_smul_right, real_inner_comm d (Y z)]
  simp_rw [hR]
  rw [integral_add (iY.sub' ip) (iW.mul_const _), integral_sub iY ip, integral_const_mul,
    integral_mul_const, hp, hW]
  ring

end HarmonicMap
