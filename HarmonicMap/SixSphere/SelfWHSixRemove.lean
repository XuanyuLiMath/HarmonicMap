module

public import HarmonicMap.SixSphere.SelfPairIntegral
import Mathlib.Tactic.Ring

/-!
# Subtracting a first-mode test

III.4F.2 of `main.tex`. The normalized projection onto a test removes the
square of its pairing divided by its squared norm. The zero test
can be used for a term absent by parity.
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
local notation "𝓛" => Lp ℝ 2 μ
local notation "𝓗" => Lp ℝ 2 σ

/-- Subtract one multiple of a test function from a scalar source. -/
theorem self_wh_six_remove (a : 𝔼) (ha : ‖a‖ = 1) {f g : ℝ → ℝ}
    (hf : ContinuousOn f (Icc (-1) 1)) (hg : ContinuousOn g (Icc (-1) 1))
    (c : ℝ) :
    let ν := (μ).map (fun ξ : 𝕊 => (⟪(ξ : 𝔼), a⟫ : ℝ))
    let p := ∫ t, g t * f t ∂ν
    c ^ 2 * (∫ t, g t ^ 2 ∂ν) = c →
    (∫ t, (f t - c * p * g t) ^ 2 ∂ν) = (∫ t, f t ^ 2 ∂ν) - c * p ^ 2 := by
  intro ν p he
  have iF : Integrable (fun t => f t ^ 2) ν := self_pair_integrable a ha (hf.pow 2)
  have ig : Integrable (fun t => g t ^ 2) ν := self_pair_integrable a ha (hg.pow 2)
  have ip : Integrable (fun t => g t * f t) ν := self_pair_integrable a ha (hg.mul hf)
  have hi : Integrable (fun t => f t ^ 2 - 2 * (c * p) * (g t * f t)) ν :=
    iF.sub (ip.const_mul _)
  have h (t) : (f t - c * p * g t) ^ 2 =
      f t ^ 2 - 2 * (c * p) * (g t * f t) + (c * p) ^ 2 * g t ^ 2 := by ring
  simp_rw [h]
  rw [integral_add hi (ig.const_mul _), integral_sub iF (ip.const_mul _),
    integral_const_mul, integral_const_mul]
  change (∫ t, f t ^ 2 ∂ν) - 2 * (c * p) * p +
    (c * p) ^ 2 * (∫ t, g t ^ 2 ∂ν) = _
  rw [mul_pow, mul_right_comm (c ^ 2) (p ^ 2), he]
  ring

end HarmonicMap
