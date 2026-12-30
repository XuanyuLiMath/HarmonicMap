module

public import HarmonicMap.SixSphere.SelfLRPoly
public import HarmonicMap.SixSphere.SelfLRTailCoeff
public import HarmonicMap.SixSphere.SelfLRTail
import Mathlib.Tactic.Linarith

/-!
# Orthogonal splitting at the fourth radial mode

III.6B.3 of `main.tex`. The first three even moments of
the residual vanish. This gives a common decomposition for
both sources and the full quadratic mass.
-/

open MeasureTheory Metric Set
open scoped RealInnerProductSpace

public section

namespace HarmonicMap

local notation "𝔼" => EuclideanSpace ℝ (Fin 7)
local notation "𝕊" => sphere (0 : 𝔼) 1
local notation "μ" => sphereMeasure 𝔼

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]

private theorem lr_right (a : 𝔼) (ha : ‖a‖ = 1) {f g : ℝ → E}
    (hf : ContinuousOn f (Icc (-1) 1)) (hg : ContinuousOn g (Icc (-1) 1)) :
    let ν := (μ).map (fun ξ : 𝕊 => (⟪(ξ : 𝔼), a⟫ : ℝ))
    (∫ t, ⟪f t, selfLRTail ν g t⟫ ∂ν) = (∫ t, ⟪f t, g t⟫ ∂ν) -
      (⟪selfLLCoeff ν f 0, selfLLCoeff ν g 0⟫ + ⟪selfLLCoeff ν f 2, selfLLCoeff ν g 2⟫ +
       ⟪selfLLCoeff ν f 4, selfLLCoeff ν g 4⟫) := by
  intro ν
  let x := selfLLCoeff ν g 0
  let y := selfLLCoeff ν g 2
  let z := selfLLCoeff ν g 4
  have hp : ContinuousOn (selfLRPoly x y z) (Icc (-1) 1) :=
    ((continuous_const.add ((self_zonal_continuous 2).smul continuous_const)).add
      ((self_zonal_continuous 4).smul continuous_const)).continuousOn
  have hi : Integrable (fun t => ⟪f t, g t⟫) ν :=
    self_pair_integrable a ha (hf.inner (𝕜 := ℝ) hg)
  have hj : Integrable (fun t => ⟪f t, selfLRPoly x y z t⟫) ν :=
    self_pair_integrable a ha (hf.inner (𝕜 := ℝ) hp)
  change (∫ t, ⟪f t, g t - selfLRPoly x y z t⟫ ∂ν) = _
  simp_rw [inner_sub_right]
  rw [integral_sub hi hj]
  exact congrArg ((∫ t, ⟪f t, g t⟫ ∂ν) - ·) (self_lr_poly a ha hf x y z)

/-- Decompose a signed pairing into the three retained coordinates and the residual pairing. -/
theorem self_lr_radial_pair (a : 𝔼) (ha : ‖a‖ = 1) {f g : ℝ → E}
    (hf : ContinuousOn f (Icc (-1) 1)) (hg : ContinuousOn g (Icc (-1) 1)) :
    let ν := (μ).map (fun ξ : 𝕊 => (⟪(ξ : 𝔼), a⟫ : ℝ))
    (∫ t, ⟪f t, g t⟫ ∂ν) =
      (⟪selfLLCoeff ν f 0, selfLLCoeff ν g 0⟫ + ⟪selfLLCoeff ν f 2, selfLLCoeff ν g 2⟫) +
      ⟪selfLLCoeff ν f 4, selfLLCoeff ν g 4⟫ + (∫ t, ⟪selfLRTail ν f t, selfLRTail ν g t⟫ ∂ν) := by
  intro ν
  have h := lr_right a ha hf hg
  have hp := lr_right a ha (self_lr_tail_continuous ν hg) hf
  obtain ⟨h₀, h₂, h₄⟩ := self_lr_tail_coeff a ha hg
  have hh (t : ℝ) (y : E) : ⟪selfLRTail ν g t, y⟫ = ⟪y, selfLRTail ν g t⟫ :=
    real_inner_comm _ _
  dsimp only [ν] at hp h hh ⊢
  simp only [h₀, h₂, h₄, inner_zero_left, add_zero, sub_zero, hh] at hp
  linarith only [hp, h]

end HarmonicMap
