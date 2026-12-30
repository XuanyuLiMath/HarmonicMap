module

public import HarmonicMap.SixSphere.SelfFOProfiles
public import HarmonicMap.SixSphere.SelfXOOddLinear
public import HarmonicMap.SixSphere.SelfZonalBasic
import HarmonicMap.SixSphere.SelfAngularPoles
import HarmonicMap.SixSphere.SelfAWMean
import HarmonicMap.SixSphere.SelfXOIntegrable
import Mathlib.MeasureTheory.SpecificCodomains.WithLp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Matching the odd coordinate moments

III.5D.4 of `main.tex`. The coordinatewise coefficients of (FO3)
agree with the zonal vector integrals of (XO), including degree three.
-/

open MeasureTheory Metric Set
open scoped RealInnerProductSpace

public section

namespace HarmonicMap

local notation "𝔼" => EuclideanSpace ℝ (Fin 7)
local notation "𝔽" => EuclideanSpace ℝ (Fin 6)
local notation "𝕊" => sphere (0 : 𝔼) 1
local notation "𝕋" => sphere (0 : 𝔽) 1
local notation "μ" => sphereMeasure 𝔼
local notation "σ" => sphereMeasure 𝔽

/-- Identification of the reflected angular means and zonal coefficients. -/
theorem self_fo_moments {u : 𝔼 → 𝔼} (hu : IsSmoothLink 6 6 u)
    {e f : OrthonormalBasis (Fin 7) ℝ 𝔼} {α : Fin 7 → ℝ}
    (hA : ∀ i, firstHarmonic u (e i) = α i • f i) :
    let B := fun y : 𝔽 => ∑ i : Fin 6, (y i : ℝ) • e i.castSucc
    let a := e (Fin.last 6)
    let ν := (μ).map (fun ξ : 𝕊 => (⟪(ξ : 𝔼), a⟫ : ℝ))
    let s := fun t : ℝ => 1 - t ^ 2
    let X := fun (t : ℝ) (η : 𝕋) => B (Real.sqrt (s t) • (η : 𝔽)) + t • a
    let Y := fun t (i : Fin 6) => ∫ η, (⟪u (X t η), f i.castSucc⟫ : ℝ) ∂σ
    let U := fun t => WithLp.toLp 2 (fun i => (Y t i + Y (-t) i) / 2)
    let F := fun t => WithLp.toLp 2 (fun i => (Y t i - Y (-t) i) / 2)
    let P := fun ξ : 𝔼 => WithLp.toLp 2 (fun i : Fin 6 => (⟪ξ, f i.castSucc⟫ : ℝ))
    let V := fun t => ∫ η, P (u (X t η)) ∂σ
    let W := fun t => (2 : ℝ)⁻¹ • (V t - V (-t))
    ContinuousOn F (Icc (-1) 1) ∧ (∫ t, t • F t ∂ν) = 0 ∧
      U =ᵐ[ν] (fun t => (2 : ℝ)⁻¹ • (V t + V (-t))) ∧ F =ᵐ[ν] W ∧
      ∀ j, WithLp.toLp 2 (fun i => selfZonalCoeff ν (fun t => F t i) j) =
        ∫ t, selfZonal j t • W t ∂ν := by
  intro B a ν s X Y U F P V W
  let p := fun t η => P (u (X t η))
  have ha : ‖a‖ = 1 := e.norm_eq_one _
  have hV (t : ℝ) (ht : t ∈ Icc (-1 : ℝ) 1) (i : Fin 6) : V t i = Y t i := by
    have cp : Continuous (p t) :=
      self_aw_slice (g := p) (self_aw_coordinates hu e f).2 ht
    have hi : Integrable (p t) σ := integrable_sphere_of_continuous 5 _ cp
    unfold V
    rw [eval_integral_piLp hi.eval_piLp]
  have h (t : ℝ) (ht : 0 < 1 - t ^ 2) :
      U t = (2 : ℝ)⁻¹ • (V t + V (-t)) ∧ F t = W t := by
    have ht' : t ∈ Icc (-1 : ℝ) 1 := ⟨by nlinarith only [ht], by nlinarith only [ht]⟩
    have hn : -t ∈ Icc (-1 : ℝ) 1 := ⟨by nlinarith only [ht], by nlinarith only [ht]⟩
    constructor <;> ext i <;>
      simp only [U, F, W, PiLp.smul_apply, PiLp.add_apply, PiLp.sub_apply,
        smul_eq_mul, hV t ht', hV (-t) hn] <;> ring
  have hF : F =ᵐ[ν] W := by
    filter_upwards [(self_angular_poles a ha).1] with t ht
    exact (h t ht).2
  have cf : ContinuousOn F (Icc (-1) 1) :=
    (PiLp.continuous_toLp 2 (fun _ : Fin 6 => ℝ)).comp_continuousOn
      (f := fun t i => F t i) (continuousOn_pi.mpr fun i => (self_fo_profiles hu hA i).1)
  refine ⟨cf, ?_, ?_, hF, ?_⟩
  · refine Eq.trans (integral_congr_ae ?_) (self_xo_odd_linear hu hA)
    filter_upwards [hF] with t ht
    exact congrArg (t • ·) ht
  · filter_upwards [(self_angular_poles a ha).1] with t ht
    exact (h t ht).1
  · intro j
    have hi : Integrable (fun t => selfZonal j t • F t) ν :=
      self_xo_integrable a ha ((self_zonal_continuous j).continuousOn.smul cf)
    trans ∫ t, selfZonal j t • F t ∂ν
    · ext i
      exact (eval_integral_piLp hi.eval_piLp i).symm
    · refine integral_congr_ae ?_
      filter_upwards [hF] with t ht
      exact congrArg (selfZonal j t • ·) ht

end HarmonicMap
