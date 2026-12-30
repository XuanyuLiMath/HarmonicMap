module

public import HarmonicMap.Defs.SelfCyl
import HarmonicMap.SixSphere.SelfAngularLaw
import HarmonicMap.SixSphere.SelfAngularFrame
import HarmonicMap.SixSphere.SelfAngularPoles
import Mathlib.Tactic.Linarith

/-!
# Inner products of angular profiles

III.2A.1 and III.4E.3 of `main.tex`. The signed height law disintegrates
the round pairing into the angular pairings on the latitudes.
-/

open MeasureTheory Metric Set
open scoped ContDiff RealInnerProductSpace

public section

namespace HarmonicMap

local notation "𝔼" => EuclideanSpace ℝ (Fin 7)
local notation "𝔽" => EuclideanSpace ℝ (Fin 6)
local notation "𝕊" => sphere (0 : 𝔼) 1
local notation "𝕋" => sphere (0 : 𝔽) 1
local notation "μ" => sphereMeasure 𝔼
local notation "σ" => sphereMeasure 𝔽
local notation "𝓛" => Lp ℝ 2 μ
local notation "𝓗" => Lp ℝ 2 σ

/-- The angular representatives recover the original inner product. -/
theorem self_cyl_profile_inner {e : OrthonormalBasis (Fin 7) ℝ 𝔼}
    {φ ψ : 𝓛} {U W : ℝ → 𝓗} (h : selfCylProfile e φ U) (h' : selfCylProfile e ψ W) :
    let a := e (Fin.last 6)
    let ν := (μ).map (fun ξ : 𝕊 => (⟪(ξ : 𝔼), a⟫ : ℝ))
    ⟪φ, ψ⟫ = ∫ z, ⟪U z, W z⟫ ∂ν := by
  intro a ν
  obtain ⟨f, -, hf, hu⟩ := h
  obtain ⟨g, -, hg, hw⟩ := h'
  obtain ⟨B, hB, h₁, h₂⟩ := self_angular_frame e
  have ha : ‖a‖ = 1 := e.norm_eq_one _
  let F := fun ξ => (⟪f ξ, g ξ⟫ : ℝ)
  have he : (fun ξ : 𝕊 => (⟪φ ξ, ψ ξ⟫ : ℝ)) =ᵐ[μ] fun ξ => F ξ := by
    filter_upwards [hf, hg] with ξ hp hq
    exact congrArg₂ (inner ℝ) hp hq
  have hi : Integrable (fun ξ : 𝕊 => F ξ) μ :=
    (L2.integrable_inner (𝕜 := ℝ) φ ψ).congr he
  have hc := (self_angular_fubini B a h₁ ha _ h₂ F hi).2
  rw [L2.inner_def, integral_congr_ae he, hc]
  refine integral_congr_ae ?_
  filter_upwards [(self_angular_poles a ha).1] with z hz
  have hz' : z ∈ Icc (-1 : ℝ) 1 := ⟨by nlinarith only [hz], by nlinarith only [hz]⟩
  rw [L2.inner_def]
  refine integral_congr_ae ?_
  filter_upwards [hu z hz', hw z hz'] with η hp hq
  rw [hp, hq]
  change F (B (Real.sqrt (1 - z ^ 2) • (η : 𝔽)) + z • a) = _
  rw [hB]

end HarmonicMap
