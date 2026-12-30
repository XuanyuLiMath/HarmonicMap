module

public import HarmonicMap.SixSphere.SelfLOBlock
public import HarmonicMap.SixSphere.SelfLOBessel
import Mathlib.Tactic.Ring

/-!
# The inverse bound on radial profiles

III.6B.2 of `main.tex`. The two low moments are orthogonal.
Bessel's inequality gives the nonnegative mass necessary for
the inverse estimate on all the higher modes.
-/

open MeasureTheory Metric Set
open scoped RealInnerProductSpace

public section

namespace HarmonicMap

local notation "𝔼" => EuclideanSpace ℝ (Fin 7)
local notation "𝕊" => sphere (0 : 𝔼) 1
local notation "μ" => sphereMeasure 𝔼

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- The exact form (EV5) in the block notation of (EV6). -/
theorem self_lo_form (ν : Measure ℝ) (C L k τ b : ℝ) (f : ℝ → E) :
    selfLLBound ν C L k τ b f =
      selfLOForm (selfLKA ν C L k τ) (selfLKP ν L k τ) (selfLKReduced ν C L k τ b)
        (selfLKD ν C L k τ b) (selfLLCoeff ν f 0) (selfLLCoeff ν f 2) (selfLOHigh ν f) := by
  dsimp only [selfLLBound, selfLOForm, selfLOHigh]
  ring

/-- The inverse bound (EV6) in the signed height measure for any admissible block. -/
theorem self_lo_profile [CompleteSpace E] (V : Submodule ℝ E) [FiniteDimensional ℝ V]
    (a : 𝔼) (ha : ‖a‖ = 1) {f : ℝ → E}
    (hf : ContinuousOn f (Icc (-1) 1)) (hm : ∀ t, f t ∈ V)
    {A P Z D L : ℝ} (hl : 0 < L) (hd : L ≤ D) (he : L < Z) (hA : P ^ 2 / (Z - L) < A) :
    let ν := (μ).map (fun ξ : 𝕊 => (⟪(ξ : 𝔼), a⟫ : ℝ))
    let x := selfLLCoeff ν f 0
    let y := selfLLCoeff ν f 2
    let d := A - P ^ 2 / (Z - L)
    selfLOInverse A P Z D x y (selfLOHigh ν f) ≤
      L⁻¹ * (∫ t, ‖f t‖ ^ 2 ∂ν) + max (d⁻¹ - L⁻¹) 0 * ‖x‖ ^ 2 := by
  intro ν x y d
  have hr : 0 ≤ selfLOHigh ν f := sub_nonneg.mpr (self_lo_bessel V a ha hf hm)
  have h := (self_lo_block hl hd he hA x y hr).2.2.2
  have hh : ‖x‖ ^ 2 + ‖y‖ ^ 2 + selfLOHigh ν f = ∫ t, ‖f t‖ ^ 2 ∂ν := by
    unfold selfLOHigh x y
    ring
  rw [hh] at h
  exact h

end HarmonicMap
