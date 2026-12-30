module

public import HarmonicMap.Defs.SelfNG
public import HarmonicMap.Defs.SelfMZ
import Mathlib.Tactic.Module

/-!
# The signed shift for a two-vector profile

III.7B.4 of `main.tex`. Apply the same elimination to the two input
triples, including the derivative needed in III.7B.5.
-/

open MeasureTheory Metric Set Matrix
open scoped ContDiff RealInnerProductSpace Matrix.Norms.Frobenius

public section

namespace HarmonicMap

local notation "𝔼" => EuclideanSpace ℝ (Fin 7)
local notation "𝔽" => EuclideanSpace ℝ (Fin 6)
local notation "𝕊" => sphere (0 : 𝔼) 1
local notation "𝕋" => sphere (0 : 𝔽) 1
local notation "μ" => sphereMeasure 𝔼
local notation "σ" => sphereMeasure 𝔽
local notation "𝓛" => Lp ℝ 2 σ
local notation "𝓑" => (Fin 6 → 𝓛)
local notation "𝓢" => (𝓛 × 𝓛 × 𝓑)
local notation "𝕄" => Matrix (Fin 6) (Fin 6) ℝ

local notation "𝓡" => (ℝ × ℝ × ℝ)

/-- Lift scalar bounds for the inverse to the vector profile in (FI13). -/
theorem self_ng_row {ν : Measure ℝ} {x : ℝ → 𝔽} {b v : 𝔽}
    {l₀ u₀ l₁ u₁ l₂ u₂ w L₀ U₀ L₁ U₁ L₂ U₂ W : ℝ}
    (hx : selfMZRow ν x b v l₀ u₀ l₁ u₁ l₂ u₂ w L₀ U₀ L₁ U₁ L₂ U₂ W)
    (A P E D : ℝ) {a b' c d e f g h i j k l : ℝ}
    (hb : ∀ {x y z : ℝ}, x ∈ Icc l₀ u₀ → y ∈ Icc l₁ u₁ → z ∈ Icc l₂ u₂ →
      selfNFWithin (selfNFShift A P E D x y z) a b' c d e f)
    (hv : ∀ {x y z : ℝ}, x ∈ Icc L₀ U₀ → y ∈ Icc L₁ U₁ → z ∈ Icc L₂ U₂ →
      selfNFWithin (selfNFShift A P E D x y z) g h i j k l) :
    ∃ r s : 𝓡, selfNFWithin r a b' c d e f ∧ selfNFWithin s g h i j k l ∧
      (∀ t, selfLRStar ν A P E D x t = selfNGValue r t • b + selfNGValue s t • v) ∧
      ∀ t, selfMQDeriv ν A P E D x t = selfNGDeriv r t • b + selfNGDeriv s t • v := by
  obtain ⟨-, a₀, a₁, a₂, c₀, c₁, c₂, h₁, h₂, hx₀, hx₂, hx₄, -⟩ := hx
  refine ⟨_, _, hb h₁.1 h₁.2.1 h₁.2.2, hv h₂.1 h₂.2.1 h₂.2.2, ?_, ?_⟩
  · intro t
    simp only [selfLRStar, selfLRPoly, selfLRZero, selfLRTwo, selfLRFour,
      selfNGValue, selfNFShift, hx₀, hx₂, hx₄, div_eq_mul_inv]
    module
  · intro t
    simp only [selfMQDeriv, selfLRTwo, selfLRZero, selfLRFour,
      selfNGDeriv, selfNFShift, hx₀, hx₂, hx₄, div_eq_mul_inv]
    module

end HarmonicMap
