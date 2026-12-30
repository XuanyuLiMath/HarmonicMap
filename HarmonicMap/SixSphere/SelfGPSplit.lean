module

public import HarmonicMap.SixSphere.SelfGPHeight
import HarmonicMap.SixSphere.SelfEvenMoments
import HarmonicMap.SixSphere.SelfPairIntegral
import Mathlib.Tactic.Ring

/-!
# Expanding the odd average in the weak coupling

III.4A.5, `main.tex` lines 13976–13996. Keep the height-weighted
mass of the odd remainder. Its vanishing first moment allows two
different centerings of the mixed coefficients.
-/

open MeasureTheory Set
open scoped RealInnerProductSpace

public section

namespace HarmonicMap

local notation "𝔼" => EuclideanSpace ℝ (Fin 7)
local notation "𝕊" => Metric.sphere (0 : 𝔼) 1
local notation "μ" => sphereMeasure 𝔼

private theorem gp_split_integral (a : 𝔼) (ha : ‖a‖ = 1)
    {f g h k F : ℝ → ℝ} (hf : ContinuousOn f (Icc (-1) 1))
    (hg : ContinuousOn g (Icc (-1) 1)) (hh : ContinuousOn h (Icc (-1) 1))
    (hk : ContinuousOn k (Icc (-1) 1)) (A B D : ℝ)
    (he : ∀ t, F t = A * f t + B * g t + h t + D * k t) :
    let ν := (μ).map (fun ξ : 𝕊 => (⟪(ξ : 𝔼), a⟫ : ℝ))
    (∫ t, k t ∂ν) = 0 →
    (∫ t, F t ∂ν) = A * (∫ t, f t ∂ν) + B * (∫ t, g t ∂ν) + ∫ t, h t ∂ν := by
  intro ν h₀
  have i₁ := (self_pair_integrable a ha hf).const_mul A
  have i₂ := (self_pair_integrable a ha hg).const_mul B
  have i₃ := self_pair_integrable a ha hh
  have i₄ := (self_pair_integrable a ha hk).const_mul D
  have h₁ := integral_add ((i₁.add i₂).add i₃) i₄
  have h₂ := integral_add (i₁.add i₂) i₃
  simp only [Pi.add_apply] at h₁ h₂
  simp_rw [he]
  rw [h₁, h₂, integral_add i₁ i₂, integral_const_mul, integral_const_mul, integral_const_mul,
    h₀, mul_zero, add_zero]

/-- The two exact expansions used to separate the signed fourth moment from the odd terms. -/
theorem self_gp_split (a : 𝔼) (ha : ‖a‖ = 1) {g h : ℝ → ℝ}
    (hg : ContinuousOn g (Icc (-1) 1)) (hh : ContinuousOn h (Icc (-1) 1)) (α h₀ : ℝ) :
    let ν := (μ).map (fun ξ : 𝕊 => (⟪(ξ : 𝔼), a⟫ : ℝ))
    let r := fun t : ℝ => Real.sqrt (1 - t ^ 2)
    let O := fun t => α * t + g t
    let H := fun t => h₀ + h t
    (∫ t, t * g t ∂ν) = 0 →
    (∫ t, (t * O t) ^ 2 ∂ν) = α ^ 2 / 21 +
      2 * α * (∫ t, t * (t ^ 2 - 1 / 3) * g t ∂ν) + (∫ t, (t * g t) ^ 2 ∂ν) ∧
    (∫ t, r t * t * selfWRU (t ^ 2) * H t * O t ∂ν) =
      α * (∫ t, r t * t ^ 2 * selfWRU (t ^ 2) * H t ∂ν) +
      h₀ * (∫ t, t * (r t * selfWRU (t ^ 2) - 22.5) * g t ∂ν) +
      (∫ t, r t * t * selfWRU (t ^ 2) * h t * g t ∂ν) := by
  intro ν r O H hk
  have htg : ContinuousOn (fun t => t * g t) (Icc (-1) 1) := by fun_prop
  constructor
  · have he := gp_split_integral a ha
      (f := fun t => (t ^ 2) ^ 2) (g := fun t => t * (t ^ 2 - 1 / 3) * g t)
      (h := fun t => (t * g t) ^ 2) (F := fun t => (t * O t) ^ 2)
      (by fun_prop) (by fun_prop) (by fun_prop) htg (α ^ 2) (2 * α) (2 * α / 3)
      (by intro t; unfold O; ring) hk
    have h₄ : (∫ t, (t ^ 2) ^ 2 ∂ν) = 1 / 21 := by
      exact (self_even_moments a ha 2).2.1.trans (by norm_num)
    rw [he, h₄]
    ring
  · exact gp_split_integral a ha
      (f := fun t => r t * t ^ 2 * selfWRU (t ^ 2) * H t)
      (g := fun t => t * (r t * selfWRU (t ^ 2) - 22.5) * g t)
      (h := fun t => r t * t * selfWRU (t ^ 2) * h t * g t)
      (F := fun t => r t * t * selfWRU (t ^ 2) * H t * O t)
      (by unfold r H selfWRU; fun_prop) (by unfold r selfWRU; fun_prop)
      (by unfold r selfWRU; fun_prop) htg α h₀ (22.5 * h₀) (by intro t; unfold O H; ring) hk

end HarmonicMap
