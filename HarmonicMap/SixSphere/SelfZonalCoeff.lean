module

public import HarmonicMap.SixSphere.SelfZonalBasic
public import HarmonicMap.SixSphere.SelfPairIntegral
import Mathlib.Tactic.Ring

/-!
# Coefficients of multiplication by signed height

III.2D.3, `main.tex` lines 11662–11776. Multiplication by the height
coordinate is symmetric for the height law. Only the two neighboring
modes enter each coefficient.
-/

open MeasureTheory Set
open scoped RealInnerProductSpace

public section

namespace HarmonicMap

local notation "𝔼" => EuclideanSpace ℝ (Fin 7)
local notation "𝕊" => Metric.sphere (0 : 𝔼) 1
local notation "μ" => sphereMeasure 𝔼


/-- Each coefficient pairing is integrable. -/
theorem self_zonal_integrable (a : 𝔼) (ha : ‖a‖ = 1) {f : ℝ → ℝ}
    (hf : ContinuousOn f (Icc (-1) 1)) (j : ℕ) :
    let ν := (μ).map (fun ξ : 𝕊 => (⟪(ξ : 𝔼), a⟫ : ℝ))
    Integrable (fun t => selfZonal j t * f t) ν :=
  self_pair_integrable a ha ((self_zonal_continuous j).continuousOn.mul hf)

/-- Linearity of each coefficient on continuous profiles. -/
theorem self_zonal_linear (a : 𝔼) (ha : ‖a‖ = 1) {f g : ℝ → ℝ}
    (hf : ContinuousOn f (Icc (-1) 1)) (hg : ContinuousOn g (Icc (-1) 1))
    (u v : ℝ) (j : ℕ) :
    let ν := (μ).map (fun ξ : 𝕊 => (⟪(ξ : 𝔼), a⟫ : ℝ))
    selfZonalCoeff ν (fun t => u * f t + v * g t) j =
      u * selfZonalCoeff ν f j + v * selfZonalCoeff ν g j := by
  intro ν
  have h₁ : Integrable (fun t => u * (selfZonal j t * f t)) ν :=
    (self_zonal_integrable a ha hf j).const_mul _
  have h₂ : Integrable (fun t => v * (selfZonal j t * g t)) ν :=
    (self_zonal_integrable a ha hg j).const_mul _
  unfold selfZonalCoeff
  rw [← integral_const_mul, ← integral_const_mul v, ← integral_add h₁ h₂]
  refine integral_congr_ae (Filter.Eventually.of_forall fun t => ?_)
  dsimp only
  ring

/-- Coefficient recurrence for multiplication by height. -/
theorem self_zonal_mul (a : 𝔼) (ha : ‖a‖ = 1) {f : ℝ → ℝ}
    (hf : ContinuousOn f (Icc (-1) 1)) (j : ℕ) :
    let ν := (μ).map (fun ξ : 𝕊 => (⟪(ξ : 𝔼), a⟫ : ℝ))
    selfZonalCoeff ν (fun t => t * f t) j =
      selfZonalC j * selfZonalCoeff ν f (j + 1) +
      selfZonalLower j * selfZonalCoeff ν f (j - 1) := by
  intro ν
  have h₁ : Integrable (fun t => selfZonalC j * (selfZonal (j + 1) t * f t)) ν :=
    (self_zonal_integrable a ha hf (j + 1)).const_mul _
  have h₂ : Integrable (fun t => selfZonalLower j * (selfZonal (j - 1) t * f t)) ν :=
    (self_zonal_integrable a ha hf (j - 1)).const_mul _
  unfold selfZonalCoeff
  rw [← integral_const_mul, ← integral_const_mul (selfZonalLower j), ← integral_add h₁ h₂]
  refine integral_congr_ae (Filter.Eventually.of_forall fun t => ?_)
  dsimp only
  rw [← mul_assoc, mul_comm (selfZonal j t), self_zonal_step]
  ring

/-- Symmetry for the coefficient of one mode in another. -/
theorem self_zonal_symm (ν : Measure ℝ) (j k : ℕ) :
    selfZonalCoeff ν (selfZonal j) k = selfZonalCoeff ν (selfZonal k) j := by
  unfold selfZonalCoeff
  exact integral_congr_ae (Filter.Eventually.of_forall fun _ => mul_comm _ _)

end HarmonicMap
