module

public import HarmonicMap.SixSphere.SelfLRRadialPair
import Mathlib.Tactic.Ring

/-!
# The diagonal part of the radial splitting

III.6B.3 of `main.tex`. The fourth radial coordinate and
the tail have the same weight in the original form.
-/

open MeasureTheory Metric Set
open scoped RealInnerProductSpace

public section

namespace HarmonicMap

local notation "𝔼" => EuclideanSpace ℝ (Fin 7)
local notation "𝕊" => sphere (0 : 𝔼) 1
local notation "μ" => sphereMeasure 𝔼

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]

/-- The full squared mass in the first three even coordinates and their complement. -/
theorem self_lr_mass (a : 𝔼) (ha : ‖a‖ = 1) {x : ℝ → E} (hx : ContinuousOn x (Icc (-1) 1)) :
    let ν := (μ).map (fun ξ : 𝕊 => (⟪(ξ : 𝔼), a⟫ : ℝ))
    (∫ t, ‖x t‖ ^ 2 ∂ν) = ‖selfLLCoeff ν x 0‖ ^ 2 + ‖selfLLCoeff ν x 2‖ ^ 2 +
      ‖selfLLCoeff ν x 4‖ ^ 2 + ∫ t, ‖selfLRTail ν x t‖ ^ 2 ∂ν := by
  simpa only [real_inner_self_eq_norm_sq] using self_lr_radial_pair a ha hx hx

/-- The decomposition of the quadratic block used to price the two sources. -/
theorem self_lr_form (a : 𝔼) (ha : ‖a‖ = 1) {x : ℝ → E}
    (hx : ContinuousOn x (Icc (-1) 1)) (A P Z D : ℝ) :
    let ν := (μ).map (fun ξ : 𝕊 => (⟪(ξ : 𝔼), a⟫ : ℝ))
    let m := selfLLCoeff ν x 0
    let n := selfLLCoeff ν x 2
    selfLPColumn ν A P Z D x = (A * ‖m‖ ^ 2 + 2 * P * ⟪m, n⟫ + Z * ‖n‖ ^ 2) +
      D * (‖selfLLCoeff ν x 4‖ ^ 2 + ∫ t, ‖selfLRTail ν x t‖ ^ 2 ∂ν) := by
  intro ν m n
  unfold selfLPColumn selfLOForm selfLOHigh m n ν
  rw [self_lr_mass a ha hx]
  ring

end HarmonicMap
