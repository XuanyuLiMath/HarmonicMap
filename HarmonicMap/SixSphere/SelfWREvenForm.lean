module

public import HarmonicMap.SixSphere.SelfWRIntegrable
import HarmonicMap.SixSphere.SelfWREven
import HarmonicMap.SixSphere.SelfWRPoint
import HarmonicMap.SixSphere.SelfAngularPoles
import HarmonicMap.SixSphere.SelfPairIntegral
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# The weak even average with the original coefficients

III.4A.2, `main.tex` lines 13708–13778. Restore the original
coefficients under the integral after estimating the even modes.
-/

open MeasureTheory Set
open scoped RealInnerProductSpace

public section

namespace HarmonicMap

local notation "𝔼" => EuclideanSpace ℝ (Fin 7)
local notation "𝕊" => Metric.sphere (0 : 𝔼) 1
local notation "μ" => sphereMeasure 𝔼

private theorem even_point {t : ℝ} (ht : 0 < 1 - t ^ 2) (d y : ℝ) :
    6.3536 * d ^ 2 + 42.45 * (t * y) ^ 2 + 0.7789 * (d ^ 2 / (1 - t ^ 2)) -
      89.74 * y ^ 2 + 1.14 * ((1 - t ^ 2) * d ^ 2) ≤ selfWRForm t d y := by
  have hc : 6.3536 ≤ selfWRBc := by norm_num [selfWRBc]
  have hσ : 0.7789 ≤ selfWRSigma := by norm_num [selfWRSigma]
  unfold selfWRForm
  linarith only [mul_le_mul_of_nonneg_right (self_wr_point ht) (sq_nonneg y),
    mul_le_mul_of_nonneg_right hc (sq_nonneg d),
    mul_le_mul_of_nonneg_right hσ (div_nonneg (sq_nonneg d) ht.le)]

/-- The even terms of (WR) with the full radial kinetic energy and potential. -/
theorem self_wr_even_form (a : 𝔼) (ha : ‖a‖ = 1) {f D : ℝ → ℝ}
    (hf : ContinuousOn f (Icc (-1) 1)) (hD : ContinuousOn D (Icc (-1) 1))
    (hd : ∀ t ∈ Ioo (-1) 1, HasDerivAt f (D t / (1 - t ^ 2)) t)
    (he : ∀ t ∈ Icc (-1) 1, f (-t) = f t) :
    let ν := (μ).map (fun ξ : 𝕊 => (⟪(ξ : 𝔼), a⟫ : ℝ))
    let m := ∫ t, f t ∂ν
    let b := 14 * (∫ t, (t ^ 2 - 1 / 7) * f t ∂ν)
    (-83.68) * m ^ 2 + 84.9 / 14 * m * b + 0.7015 * b ^ 2 +
        28.9 * (∫ t, (f t - (m + 21 / 8 * (t ^ 2 - 1 / 7) * b)) ^ 2 ∂ν) ≤
      ∫ t, selfWRForm t (D t) (f t) ∂ν := by
  intro ν m b
  refine (self_wr_even a ha hf hD hd he).trans ?_
  have h₁ : Integrable (fun t => 6.3536 * D t ^ 2) ν :=
    self_pair_integrable a ha (by fun_prop)
  have h₂ : Integrable (fun t => 42.45 * (t * f t) ^ 2) ν :=
    self_pair_integrable a ha (by fun_prop)
  have h₃ := (self_wr_energy_integrable a ha hD).const_mul 0.7789
  have h₄ : Integrable (fun t => 89.74 * f t ^ 2) ν :=
    self_pair_integrable a ha (by fun_prop)
  have h₅ : Integrable (fun t => 1.14 * ((1 - t ^ 2) * D t ^ 2)) ν :=
    self_pair_integrable a ha (by fun_prop)
  have h₆ := integral_add (h₁.add h₂) h₃
  have h₇ := integral_sub ((h₁.add h₂).add h₃) h₄
  have h₈ := integral_add (((h₁.add h₂).add h₃).sub h₄) h₅
  simp only [Pi.add_apply, Pi.sub_apply] at h₆ h₇ h₈
  rw [← integral_const_mul, ← integral_const_mul, ← integral_const_mul,
    ← integral_const_mul, ← integral_const_mul, ← integral_add h₁ h₂,
    ← h₆, ← h₇, ← h₈]
  apply integral_mono_ae ((((h₁.add h₂).add h₃).sub h₄).add h₅)
    (self_wr_integrable a ha hf hD 0).1
  filter_upwards [(self_angular_poles a ha).1] with t ht
  exact even_point ht _ _

end HarmonicMap
