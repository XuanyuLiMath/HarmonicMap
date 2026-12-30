module

public import HarmonicMap.SixSphere.SelfXOCauchy
public import HarmonicMap.SixSphere.SelfPairIntegral
import HarmonicMap.SixSphere.SelfAngularPoles
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.Linarith

/-!
# Height-weighted mixed mass of the two strong averages

III.4D.3 of `main.tex`, (4D.1). Placing the height on the odd
factor gives the sharper pairing estimate needed after removing
the weak moment.
-/

open MeasureTheory Metric Set
open scoped RealInnerProductSpace

public section

namespace HarmonicMap

local notation "𝔼" => EuclideanSpace ℝ (Fin 7)
local notation "𝕊" => sphere (0 : 𝔼) 1
local notation "μ" => sphereMeasure 𝔼

/-- The weighted odd mass is bounded by the full odd mass. -/
theorem self_xo_mixed_mass {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (a : 𝔼) (ha : ‖a‖ = 1) {f g : ℝ → E}
    (hf : ContinuousOn f (Icc (-1) 1)) (hg : ContinuousOn g (Icc (-1) 1)) :
    let ν := (μ).map (fun ξ : 𝕊 => (⟪(ξ : 𝔼), a⟫ : ℝ))
    let F := ∫ z, ‖f z‖ ^ 2 ∂ν
    let O := ∫ z, ‖g z‖ ^ 2 ∂ν
    let W := ∫ z, z ^ 2 * ‖g z‖ ^ 2 ∂ν
    let I := ∫ z, z * ⟪f z, g z⟫ ∂ν
    0 ≤ F ∧ 0 ≤ W ∧ W ≤ O ∧ I ^ 2 ≤ F * W := by
  intro ν F O W I
  have iW : Integrable (fun z => z ^ 2 * ‖g z‖ ^ 2) ν :=
    self_pair_integrable a ha (by fun_prop)
  have iO : Integrable (fun z => ‖g z‖ ^ 2) ν := self_pair_integrable a ha (hg.norm.pow 2)
  have iF : Integrable (fun z => ‖f z‖ ^ 2) ν := self_pair_integrable a ha (hf.norm.pow 2)
  have iI : Integrable (fun z => z * ⟪f z, g z⟫) ν := self_pair_integrable a ha (by fun_prop)
  refine ⟨integral_nonneg fun _ => sq_nonneg _,
    integral_nonneg fun _ => mul_nonneg (sq_nonneg _) (sq_nonneg _), ?_, ?_⟩
  · refine integral_mono_ae iW iO ?_
    filter_upwards [(self_angular_poles a ha).1] with z hz
    exact mul_le_of_le_one_left (sq_nonneg _) (by linarith only [hz])
  · refine self_xo_cauchy iF iW iI (ae_of_all _ fun z => ?_)
    refine ⟨sq_nonneg _, mul_nonneg (sq_nonneg _) (sq_nonneg _), ?_⟩
    have h := pow_le_pow_left₀ (abs_nonneg _) (abs_real_inner_le_norm (f z) (g z)) 2
    rw [sq_abs, mul_pow] at h
    rw [mul_pow, mul_left_comm (‖f z‖ ^ 2)]
    exact mul_le_mul_of_nonneg_left h (sq_nonneg z)

end HarmonicMap
