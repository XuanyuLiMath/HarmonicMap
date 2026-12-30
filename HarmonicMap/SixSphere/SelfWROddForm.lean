module

public import HarmonicMap.SixSphere.SelfWRIntegrable
import HarmonicMap.SixSphere.SelfWROdd
import HarmonicMap.SixSphere.SelfWRPoint
import HarmonicMap.SixSphere.SelfWRLinear
import HarmonicMap.SixSphere.SelfWRFlux
import HarmonicMap.SixSphere.SelfAngularPoles
import HarmonicMap.SixSphere.SelfPairIntegral
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.Linarith

/-!
# Restoring the odd linear mode

III.4A.3, `main.tex` lines 13780–13837. Bound the full
potential, then use (WH0) on the orthogonal remainder
and integrate the cross term by parts.
-/

open MeasureTheory Set
open scoped RealInnerProductSpace

public section

namespace HarmonicMap

local notation "𝔼" => EuclideanSpace ℝ (Fin 7)
local notation "𝕊" => Metric.sphere (0 : 𝔼) 1
local notation "μ" => sphereMeasure 𝔼

/-- All odd contributions to (WR) with the shift by 54. -/
theorem self_wr_odd_form (a : 𝔼) (ha : ‖a‖ = 1) {f D : ℝ → ℝ}
    (hf : ContinuousOn f (Icc (-1) 1)) (hD : ContinuousOn D (Icc (-1) 1))
    (hd : ∀ t ∈ Ioo (-1) 1, HasDerivAt f (D t / (1 - t ^ 2)) t)
    (he : ∀ t ∈ Icc (-1) 1, f (-t) = -f t) {τ : ℝ} (ht : 0 ≤ τ) (ht' : τ ≤ 1)
    (α : ℝ) :
    let ν := (μ).map (fun ξ : 𝕊 => (⟪(ξ : 𝔼), a⟫ : ℝ))
    let s := fun t : ℝ => 1 - t ^ 2
    let r := fun t => Real.sqrt (s t)
    (∫ t, t * f t ∂ν) = 0 →
    3.07 * α ^ 2 + ((37 + 18 * τ) * (∫ t, f t ^ 2 ∂ν) - 28 * τ * (∫ t, (t * f t) ^ 2 ∂ν)) +
        2 * α * (∫ t, t * (selfWRW (r t) + 54) * f t ∂ν) ≤
      (∫ t, selfWRDensity α t (α * s t + D t) (α * t + f t) ∂ν) +
        (2 * selfWRSeven / 7 - 1.75) * α ^ 2 := by
  intro ν s r h₀
  let V := fun t : ℝ => -89.74 + 42.45 * t ^ 2
  let H := fun t => selfWRFlux t * D t + t * (V t - r t * selfWRU (t ^ 2)) * f t
  have i₁ : Integrable (fun t => 7.0376 * D t ^ 2) ν :=
    self_pair_integrable a ha (by fun_prop)
  have i₂ := (self_wr_energy_integrable a ha hD).const_mul 0.6763
  have i₃ : Integrable (fun t => V t * f t ^ 2) ν :=
    self_pair_integrable a ha (by unfold V; fun_prop)
  have i₄ : Integrable (fun t => α ^ 2 * selfWRLinear t) ν :=
    self_pair_integrable a ha (by unfold selfWRLinear selfWRU; fun_prop)
  have i₅ : Integrable (fun t => 2 * α * H t) ν :=
    self_pair_integrable a ha (by unfold H selfWRFlux V r s selfWRU; fun_prop)
  have cf : ContinuousOn (fun t => α * t + f t) (Icc (-1) 1) := by fun_prop
  have cd : ContinuousOn (fun t => α * s t + D t) (Icc (-1) 1) := by unfold s; fun_prop
  have hmain : (∫ t, 7.0376 * D t ^ 2 + 0.6763 * (D t ^ 2 / s t) +
      V t * f t ^ 2 + α ^ 2 * selfWRLinear t + 2 * α * H t ∂ν) ≤
      ∫ t, selfWRDensity α t (α * s t + D t) (α * t + f t) ∂ν := by
    apply integral_mono_ae ((((i₁.add i₂).add i₃).add i₄).add i₅)
      (self_wr_integrable a ha cf cd α).2
    filter_upwards [(self_angular_poles a ha).1] with t h
    exact self_wr_odd_point h α (D t) (f t)
  have hpot : (∫ t, V t * f t ^ 2 ∂ν) =
      42.45 * (∫ t, (t * f t) ^ 2 ∂ν) - 89.74 * (∫ t, f t ^ 2 ∂ν) := by
    have h₁ : Integrable (fun t => 42.45 * (t * f t) ^ 2) ν :=
      self_pair_integrable a ha (by fun_prop)
    have h₂ : Integrable (fun t => 89.74 * f t ^ 2) ν :=
      self_pair_integrable a ha (by fun_prop)
    rw [← integral_const_mul, ← integral_const_mul, ← integral_sub h₁ h₂]
    refine integral_congr_ae (Filter.Eventually.of_forall fun t => ?_)
    unfold V
    ring
  have h₆ := integral_add (i₁.add i₂) i₃
  have h₇ := integral_add ((i₁.add i₂).add i₃) i₄
  have h₈ := integral_add (((i₁.add i₂).add i₃).add i₄) i₅
  simp only [Pi.add_apply] at h₆ h₇ h₈
  rw [h₈, h₇, h₆, integral_add i₁ i₂, hpot, integral_const_mul, integral_const_mul,
    integral_const_mul, integral_const_mul] at hmain
  have hO := self_wr_odd a ha hf hD hd he ht ht' h₀
  have hL := mul_le_mul_of_nonneg_right (self_wr_linear a ha).le (sq_nonneg α)
  rw [← self_wr_flux a ha hf hD hd h₀]
  unfold H V r s at hmain
  linarith only [hmain, hO, hL]

end HarmonicMap
