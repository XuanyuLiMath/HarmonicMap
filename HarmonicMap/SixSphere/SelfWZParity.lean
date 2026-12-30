module

public import HarmonicMap.SixSphere.SelfPairIntegral
public import Mathlib.MeasureTheory.Function.L2Space
import HarmonicMap.SixSphere.SelfAngularPoles
import HarmonicMap.SixSphere.SelfAngularReflect
import Mathlib.MeasureTheory.Group.MeasurableEquiv
import Mathlib.Tactic.Ring

/-!
# Restoring the first angular mass from its parities

III.4G.4 of `main.tex`, (4C.2). Combine the constant and
height-dependent weights before pairing opposite heights.
-/

open MeasureTheory Metric Set
open scoped RealInnerProductSpace

public section

namespace HarmonicMap

local notation "𝔼" => EuclideanSpace ℝ (Fin 7)
local notation "𝔽" => EuclideanSpace ℝ (Fin 6)
local notation "𝕊" => sphere (0 : 𝔼) 1
local notation "μ" => sphereMeasure 𝔼
local notation "𝓗" => Lp ℝ 2 (sphereMeasure 𝔽)

/-- An even weight and a constant applied to the parity masses recover the full mass. -/
theorem self_wz_parity (a : 𝔼) (ha : ‖a‖ = 1) {V E O : ℝ → 𝓗}
    (hv : ContinuousOn V (Icc (-1) 1)) (he : ContinuousOn E (Icc (-1) 1))
    (ho : ContinuousOn O (Icc (-1) 1))
    (hp : ∀ z ∈ Icc (-1 : ℝ) 1, E z = (2 : ℝ)⁻¹ • (V z - V (-z)) ∧
      O z = (2 : ℝ)⁻¹ • (V z + V (-z))) {W : ℝ → ℝ} (hw : Continuous W) (c : ℝ) :
    let ν := (μ).map (fun ξ : 𝕊 => (⟪(ξ : 𝔼), a⟫ : ℝ))
    (∫ z, W (z ^ 2) * (‖E z‖ ^ 2 + ‖O z‖ ^ 2) ∂ν) +
        c * ((∫ z, ‖E z‖ ^ 2 ∂ν) + ∫ z, ‖O z‖ ^ 2 ∂ν) =
      ∫ z, (W (z ^ 2) + c) * ‖V z‖ ^ 2 ∂ν := by
  intro ν
  let F := fun z => (W (z ^ 2) + c) * ‖V z‖ ^ 2
  let H := fun z => W (z ^ 2) * (‖E z‖ ^ 2 + ‖O z‖ ^ 2) + c * (‖E z‖ ^ 2 + ‖O z‖ ^ 2)
  have cw : ContinuousOn (fun z => W (z ^ 2)) (Icc (-1 : ℝ) 1) :=
    (hw.comp (continuous_id.pow 2)).continuousOn
  have ie : Integrable (fun z => ‖E z‖ ^ 2) ν := self_pair_integrable a ha (he.norm.pow 2)
  have io : Integrable (fun z => ‖O z‖ ^ 2) ν := self_pair_integrable a ha (ho.norm.pow 2)
  have iw : Integrable (fun z => W (z ^ 2) * (‖E z‖ ^ 2 + ‖O z‖ ^ 2)) ν :=
    self_pair_integrable a ha (cw.mul ((he.norm.pow 2).add (ho.norm.pow 2)))
  have ic : Integrable (fun z => c * (‖E z‖ ^ 2 + ‖O z‖ ^ 2)) ν := (ie.add io).const_mul c
  rw [← integral_add ie io, ← integral_const_mul, ← integral_add iw ic]
  have hf : Integrable F ν :=
    self_pair_integrable a ha ((cw.add continuousOn_const).mul (hv.norm.pow 2))
  have hr := self_angular_reflect a
  have hi : Integrable (fun z => F (-z)) ν := hr.integrable_comp_of_integrable hf
  have h : (∫ z, F (-z) ∂ν) = ∫ z, F z ∂ν :=
    hr.integral_comp (MeasurableEquiv.neg ℝ).measurableEmbedding F
  refine (self_pair_mean (H := H) hf hi rfl h ?_).2
  filter_upwards [(self_angular_poles a ha).1] with z hz
  obtain ⟨hE, hO⟩ := hp z (abs_le.mp ((sq_le_one_iff_abs_le_one z).mp (sub_pos.mp hz).le))
  unfold H F
  rw [neg_sq, hE, hO, norm_smul, norm_smul, Real.norm_eq_abs, mul_pow, mul_pow,
    sq_abs, norm_sub_sq_real, norm_add_sq_real]
  ring

end HarmonicMap
