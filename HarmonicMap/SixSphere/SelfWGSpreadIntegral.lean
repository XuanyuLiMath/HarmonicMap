module

public import HarmonicMap.SixSphere.SelfPairIntegral
import HarmonicMap.SixSphere.SelfAngularPoles
import HarmonicMap.SixSphere.SelfAngularReflect
import Mathlib.MeasureTheory.Function.L2Space
import Mathlib.MeasureTheory.Group.MeasurableEquiv
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.Ring

/-!
# The spread integral of the first angular harmonic

III.4E.1 and III.4G of `main.tex`, (4C.3) and (WH13). The radius
weight is even, so the two parity masses have the same weighted
integral in sum as the full angular mass.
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

/-- Recover the spread term of (4C.3) by combining the parity masses in (WH13). -/
theorem self_wg_spread_integral (a : 𝔼) (ha : ‖a‖ = 1) (p : ℝ)
    {V E O : ℝ → 𝓗} (hv : ContinuousOn V (Icc (-1) 1))
    (hp : ∀ z ∈ Icc (-1 : ℝ) 1, E z = (2 : ℝ)⁻¹ • (V z - V (-z)) ∧
      O z = (2 : ℝ)⁻¹ • (V z + V (-z))) :
    let ν := (μ).map (fun ξ : 𝕊 => (⟪(ξ : 𝔼), a⟫ : ℝ))
    let r := fun z : ℝ => Real.sqrt (1 - z ^ 2)
    (∫ z, 8.62 * r z * p * (‖E z‖ ^ 2 + ‖O z‖ ^ 2) ∂ν) =
      ∫ z, 8.62 * p * r z * ‖V z‖ ^ 2 ∂ν := by
  intro ν r
  let F := fun z => 8.62 * p * r z * ‖V z‖ ^ 2
  let H := fun z => 8.62 * r z * p * (‖E z‖ ^ 2 + ‖O z‖ ^ 2)
  have cr : Continuous r := by unfold r; fun_prop
  have hf : Integrable F ν := self_pair_integrable a ha
    (((continuousOn_const (c := 8.62 * p)).mul cr.continuousOn).mul (hv.norm.pow 2))
  have hr := self_angular_reflect a
  have hi : Integrable (fun z => F (-z)) ν := hr.integrable_comp_of_integrable hf
  have he : (∫ z, F (-z) ∂ν) = ∫ z, F z ∂ν :=
    hr.integral_comp (MeasurableEquiv.neg ℝ).measurableEmbedding F
  refine (self_pair_mean (H := H) hf hi rfl he ?_).2
  filter_upwards [(self_angular_poles a ha).1] with z hz
  obtain ⟨hE, hO⟩ := hp z (abs_le.mp ((sq_le_one_iff_abs_le_one z).mp (sub_pos.mp hz).le))
  have hneg : r (-z) = r z := by unfold r; rw [neg_sq]
  unfold H F
  rw [hneg, hE, hO, norm_smul, norm_smul, Real.norm_eq_abs, mul_pow, mul_pow,
    sq_abs, norm_sub_sq_real, norm_add_sq_real]
  ring

end HarmonicMap
