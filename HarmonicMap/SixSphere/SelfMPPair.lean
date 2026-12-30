module

public import HarmonicMap.Defs.SelfMP
public import HarmonicMap.SixSphere.SelfMGMode
public import HarmonicMap.SixSphere.SelfPairIntegral
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.Ring

/-!
# Bilinearity on the radial tail

III.6B.4 of `main.tex`. Subtract the three products of projection coefficients
from the full scalar product.
-/

open MeasureTheory Metric Set
open scoped RealInnerProductSpace

public section

namespace HarmonicMap

local notation "𝔼" => EuclideanSpace ℝ (Fin 7)
local notation "𝕊" => sphere (0 : 𝔼) 1
local notation "μ" => sphereMeasure 𝔼

/-- The residual mass is the diagonal value of the tail pairing. -/
theorem self_mp_diagonal (ν : Measure ℝ) (W : ℝ → ℝ) :
    selfMPPair ν W W = selfMOTail ν W := by
  simp only [selfMPPair, selfMOTail, sq]

/-- Symmetry of the tail form. -/
theorem self_mp_swap (ν : Measure ℝ) (F W : ℝ → ℝ) :
    selfMPPair ν F W = selfMPPair ν W F := by
  have h : (∫ z, F z * W z ∂ν) = ∫ z, W z * F z ∂ν := by
    simp_rw [mul_comm (F _) (W _)]
  unfold selfMPPair
  rw [h]
  ring

/-- Move the linear combination of two profiles through a radial moment. -/
theorem self_mp_line (a : 𝔼) (ha : ‖a‖ = 1)
    {H F G : ℝ → ℝ} (hh : ContinuousOn H (Icc (-1) 1))
    (hf : ContinuousOn F (Icc (-1) 1)) (hg : ContinuousOn G (Icc (-1) 1)) (c : ℝ) :
    let ν := (μ).map (fun ξ : 𝕊 => (⟪(ξ : 𝔼), a⟫ : ℝ))
    (∫ z, H z * (F z + c * G z) ∂ν) =
      (∫ z, H z * F z ∂ν) + c * (∫ z, H z * G z ∂ν) := by
  intro ν
  have i : Integrable (fun t => H t * F t) ν := self_pair_integrable a ha (hh.mul hf)
  have j : Integrable (fun t => H t * G t) ν := self_pair_integrable a ha (hh.mul hg)
  rw [← integral_const_mul, ← integral_add i (j.const_mul _)]
  refine integral_congr_ae (ae_of_all _ fun z => ?_)
  dsimp only
  ring

/-- Linearity of the residual pairing in its second argument. -/
theorem self_mp_pair (a : 𝔼) (ha : ‖a‖ = 1)
    {H F G : ℝ → ℝ} (hh : ContinuousOn H (Icc (-1) 1))
    (hf : ContinuousOn F (Icc (-1) 1)) (hg : ContinuousOn G (Icc (-1) 1)) (c : ℝ) :
    let ν := (μ).map (fun ξ : 𝕊 => (⟪(ξ : 𝔼), a⟫ : ℝ))
    selfMPPair ν H (fun z => F z + c * G z) = selfMPPair ν H F + c * selfMPPair ν H G := by
  intro ν
  have h₁ : Continuous selfMOOne := by unfold selfMOOne; fun_prop
  obtain ⟨h₃, -, h₅, -⟩ := self_mg_mode
  unfold selfMPPair
  rw [self_mp_line a ha hh hf hg c, self_mp_line a ha h₁.continuousOn hf hg c,
    self_mp_line a ha h₃.continuousOn hf hg c, self_mp_line a ha h₅.continuousOn hf hg c]
  ring

/-- Quadratic expansion of the shifted residual norm. -/
theorem self_mp_shift (a : 𝔼) (ha : ‖a‖ = 1)
    {F G : ℝ → ℝ} (hf : ContinuousOn F (Icc (-1) 1)) (hg : ContinuousOn G (Icc (-1) 1)) (c : ℝ) :
    let ν := (μ).map (fun ξ : 𝕊 => (⟪(ξ : 𝔼), a⟫ : ℝ))
    selfMOTail ν (fun z => F z + c * G z) =
      selfMOTail ν F + 2 * c * selfMPPair ν F G + c ^ 2 * selfMOTail ν G := by
  intro ν
  let J := fun z => F z + c * G z
  have hj : ContinuousOn J (Icc (-1) 1) := hf.add (continuousOn_const.mul hg)
  rw [← self_mp_diagonal ν J, self_mp_pair a ha hj hf hg, self_mp_swap ν J F,
    self_mp_swap ν J G, self_mp_pair a ha hf hf hg, self_mp_pair a ha hg hf hg,
    self_mp_diagonal, self_mp_diagonal, self_mp_swap ν G F]
  ring

end HarmonicMap
