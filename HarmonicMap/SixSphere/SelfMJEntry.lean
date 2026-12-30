module

public import HarmonicMap.Defs.SelfMJ
public import HarmonicMap.SixSphere.SelfPairIntegral
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.Ring

/-!
# Integrated form of one radial entry

III.6B.4 and III.7C.1 of `main.tex`. The latitude law is supported on
the closed interval. Both profiles need only be continuous there.
-/

open MeasureTheory Metric Set
open scoped RealInnerProductSpace

public section

namespace HarmonicMap

local notation "𝔼" => EuclideanSpace ℝ (Fin 7)
local notation "𝕊" => sphere (0 : 𝔼) 1
local notation "μ" => sphereMeasure 𝔼

/-- Continuity of the scalar radial integrand. -/
theorem self_mj_continuous {W D V : ℝ → ℝ} (hw : ContinuousOn W (Icc (-1) 1))
    (hd : ContinuousOn D (Icc (-1) 1)) (hv : ContinuousOn V (Icc (-1) 1)) :
    ContinuousOn (fun t => selfMJEntry t (W t) (D t) (V t)) (Icc (-1) 1) := by
  dsimp only [selfMJEntry]
  fun_prop

/-- Split off exactly the radial energy used in (ET2). -/
theorem self_mj_entry (a : 𝔼) (ha : ‖a‖ = 1) {W D V : ℝ → ℝ}
    (hw : ContinuousOn W (Icc (-1) 1)) (hd : ContinuousOn D (Icc (-1) 1))
    (hv : ContinuousOn V (Icc (-1) 1)) :
    let ρ := (μ).map (fun ξ : 𝕊 => (⟪(ξ : 𝔼), a⟫ : ℝ))
    (∫ t, selfMJEntry t (W t) (D t) (V t) ∂ρ) =
      selfMGEnergy ρ W D + ∫ t, V t * W t ^ 2 ∂ρ := by
  intro ρ
  have i₁ : Integrable (fun t => (6.3536 + 1.14 * (1 - t ^ 2)) * D t ^ 2) ρ :=
    self_pair_integrable a ha (by fun_prop)
  have i₂ : Integrable (fun t => 50.2 * W t ^ 2) ρ :=
    self_pair_integrable a ha (by fun_prop)
  have i₃ : Integrable (fun t => 13.5 * ((1 - t ^ 2) * W t ^ 2)) ρ :=
    self_pair_integrable a ha (by fun_prop)
  have i₄ : Integrable (fun t => V t * W t ^ 2) ρ :=
    self_pair_integrable a ha (by fun_prop)
  have i₁₂ : Integrable (fun t => (6.3536 + 1.14 * (1 - t ^ 2)) * D t ^ 2 -
      50.2 * W t ^ 2) ρ := i₁.sub i₂
  have i₁₂₃ : Integrable (fun t => (6.3536 + 1.14 * (1 - t ^ 2)) * D t ^ 2 -
      50.2 * W t ^ 2 - 13.5 * ((1 - t ^ 2) * W t ^ 2)) ρ := i₁₂.sub i₃
  unfold selfMGEnergy
  simp only [← integral_const_mul]
  rw [← integral_sub i₁ i₂, ← integral_sub i₁₂ i₃,
    ← integral_add i₁₂₃ i₄]
  refine integral_congr_ae (ae_of_all _ fun t => ?_)
  unfold selfMJEntry
  ring

end HarmonicMap
