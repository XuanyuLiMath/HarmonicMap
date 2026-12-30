module

public import HarmonicMap.Defs.SelfNL
public import HarmonicMap.SixSphere.SelfAngularPoles
import Mathlib.Tactic.Linarith

/-!
# Replacing a profile by its radius expansion

III.7B.5 of `main.tex`. All the integrations use only the interior
of the height interval. Continuity is retained on the closed interval.
-/

open MeasureTheory Metric Set Matrix
open scoped ContDiff RealInnerProductSpace Matrix.Norms.Frobenius

public section

namespace HarmonicMap

local notation "𝔼" => EuclideanSpace ℝ (Fin 7)
local notation "𝔽" => EuclideanSpace ℝ (Fin 6)
local notation "𝕊" => sphere (0 : 𝔼) 1
local notation "𝕋" => sphere (0 : 𝔽) 1
local notation "μ" => sphereMeasure 𝔼
local notation "σ" => sphereMeasure 𝔽
local notation "𝓛" => Lp ℝ 2 σ
local notation "𝓑" => (Fin 6 → 𝓛)
local notation "𝓢" => (𝓛 × 𝓛 × 𝓑)
local notation "𝕄" => Matrix (Fin 6) (Fin 6) ℝ

local notation "𝓡" => (ℝ × ℝ × ℝ)

/-- Transfer all signed projections and the norm bound to an equal profile. -/
theorem self_nl_congr (a : 𝔼) (ha : ‖a‖ = 1) {F G : ℝ → ℝ} {x : 𝓡} {s : ℝ}
    (he : ∀ t : ℝ, 0 ≤ 1 - t ^ 2 → G t = F t) :
    let ν := (μ).map (fun ξ : 𝕊 => (⟪(ξ : 𝔼), a⟫ : ℝ))
    selfNLBound ν F x s → selfNLBound ν G x s := by
  intro ν hf
  obtain ⟨hc, hp, hs, ht⟩ := hf
  have he' : G =ᵐ[ν] F := by
    filter_upwards [(self_angular_poles a ha).1] with t h using he t h.le
  have h (p : ℝ → ℝ) : (∫ t, p t * G t ∂ν) = ∫ t, p t * F t ∂ν := by
    apply integral_congr_ae
    filter_upwards [he'] with t h
    rw [h]
  have hm : (∫ t, G t ^ 2 ∂ν) = ∫ t, F t ^ 2 ∂ν := by
    apply integral_congr_ae
    filter_upwards [he'] with t h
    rw [h]
  refine ⟨hc.congr ?_, ?_, hs, ?_⟩
  · intro t h
    exact he t (by linarith only [mul_nonneg (sub_nonneg.mpr h.1) (sub_nonneg.mpr h.2)])
  · rw [selfNLProj, h selfMGThree, h selfMGFive, h selfNHSeven]
    exact hp
  · rw [selfNHTail, selfMOTail, hm, h selfMOOne, h selfMGThree, h selfMGFive, h selfNHSeven]
    exact ht

end HarmonicMap
