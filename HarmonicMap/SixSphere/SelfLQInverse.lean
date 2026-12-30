module

public import HarmonicMap.SixSphere.SelfLQBlock

/-!
# The inverse comparison for the variable source

III.7B.1 of `main.tex`. All modes outside the low block
use the common coefficient L. The constant mode retains
the explicit correction from (FI2).
-/

open MeasureTheory Metric Set
open scoped RealInnerProductSpace

public section

namespace HarmonicMap

local notation "𝔼" => EuclideanSpace ℝ (Fin 7)
local notation "𝕊" => sphere (0 : 𝔼) 1
local notation "μ" => sphereMeasure 𝔼

/-- Bound the inverse of a radial block with the two floors of (FI2). -/
theorem self_lq_inverse {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [CompleteSpace E] (V : Submodule ℝ E) [FiniteDimensional ℝ V]
    (a : 𝔼) (ha : ‖a‖ = 1) {f : ℝ → E}
    (hf : ContinuousOn f (Icc (-1) 1)) (hm : ∀ t, f t ∈ V)
    {A P Z D L B r : ℝ} (h : selfLQBlock A P Z D L B r) :
    let ν := (μ).map (fun ξ : 𝕊 => (⟪(ξ : 𝔼), a⟫ : ℝ))
    let x := selfLLCoeff ν f 0
    let y := selfLLCoeff ν f 2
    selfLOInverse A P Z D x y (selfLOHigh ν f) ≤
      L⁻¹ * (∫ t, ‖f t‖ ^ 2 ∂ν) + (B⁻¹ - L⁻¹) * ‖x‖ ^ 2 := by
  intro ν x y
  obtain ⟨hl, hd, h₀, -, hi⟩ := self_lq_block h
  have hz : L < Z := h.2.2.2.2.1
  refine (self_lo_profile V a ha hf hm hl (sub_pos.mp hd).le hz h₀).trans ?_
  exact add_le_add le_rfl (mul_le_mul_of_nonneg_right hi (sq_nonneg _))

end HarmonicMap
