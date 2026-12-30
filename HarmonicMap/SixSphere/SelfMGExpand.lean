module

public import HarmonicMap.Defs.SelfMG
public import HarmonicMap.SixSphere.SelfPairIntegral
import Mathlib.Tactic.Ring

/-!
# Polarization of the constant-weight energy

III.6B.4 of `main.tex`. The expansion uses continuity on
the closed height interval and no derivatives.
-/

open MeasureTheory Metric Set
open scoped RealInnerProductSpace

public section

namespace HarmonicMap

local notation "𝔼" => EuclideanSpace ℝ (Fin 7)
local notation "𝕊" => sphere (0 : 𝔼) 1
local notation "μ" => sphereMeasure 𝔼

private theorem mg_expand (a : 𝔼) (ha : ‖a‖ = 1) {W U : ℝ → ℝ}
    (hw : ContinuousOn W (Icc (-1) 1)) (hu : ContinuousOn U (Icc (-1) 1)) (q : ℝ) :
    let ν := (μ).map (fun ξ : 𝕊 => (⟪(ξ : 𝔼), a⟫ : ℝ))
    (∫ t, (W t - q * U t) ^ 2 ∂ν) = (∫ t, W t ^ 2 ∂ν) -
      2 * q * (∫ t, W t * U t ∂ν) + q ^ 2 * (∫ t, U t ^ 2 ∂ν) := by
  intro ν
  have i₁ : Integrable (fun t => W t ^ 2) ν := self_pair_integrable a ha (hw.pow 2)
  have i₂ : Integrable (fun t => W t * U t) ν := self_pair_integrable a ha (hw.mul hu)
  have i₃ : Integrable (fun t => U t ^ 2) ν := self_pair_integrable a ha (hu.pow 2)
  have i₀ : Integrable (fun t => W t ^ 2 - 2 * q * (W t * U t)) ν :=
    i₁.sub (i₂.const_mul (2 * q))
  rw [← integral_const_mul, ← integral_const_mul, ← integral_sub i₁ (i₂.const_mul _),
    ← integral_add i₀ (i₃.const_mul _)]
  exact integral_congr_ae (ae_of_all _ fun t => by ring)

/-- Shift the profile and its derivative by the same multiple of a test pair. -/
theorem self_mg_expand (a : 𝔼) (ha : ‖a‖ = 1) {W D U V : ℝ → ℝ}
    (hw : ContinuousOn W (Icc (-1) 1)) (hd : ContinuousOn D (Icc (-1) 1))
    (hu : ContinuousOn U (Icc (-1) 1)) (hv : ContinuousOn V (Icc (-1) 1)) (q : ℝ) :
    let ν := (μ).map (fun ξ : 𝕊 => (⟪(ξ : 𝔼), a⟫ : ℝ))
    selfMGBase ν (fun t => W t - q * U t) (fun t => D t - q * V t) =
      selfMGBase ν W D - 2 * q * selfMGForm ν W D U V + q ^ 2 * selfMGBase ν U V := by
  intro ν
  unfold selfMGBase selfMGForm ν
  rw [mg_expand a ha hd hv q, mg_expand a ha hw hu q]
  ring

end HarmonicMap
