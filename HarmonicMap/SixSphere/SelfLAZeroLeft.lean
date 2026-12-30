module

public import HarmonicMap.SixSphere.SelfLAZeroForm
public import HarmonicMap.SixSphere.SelfLACoefficients
import Mathlib.Tactic.Ring

/-!
# Keeping the derivative on the average

III.6A.3–4 of `main.tex`. For the varying linear coefficient take the left
placement, then use linearity in all three matrix coordinates.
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
local notation "𝕄" => Matrix (Fin 6) (Fin 6) ℝ

/-- The left placement at the first even pair, including the mean derivative. -/
theorem self_la_zero_left (b v F X : 𝔽) (O : 𝕄) {x y x' : 𝓑}
    (hx : ∀ k, ⇑(x k) =ᵐ[σ] fun _ => F k)
    (hX : ∀ k, ⇑(x' k) =ᵐ[σ] fun _ => X k)
    (hy : ∀ k, ⇑(y k) =ᵐ[σ] fun η => toEuclideanLin O (η : 𝔽) k)
    {t : ℝ} (ht : t ∈ Icc (-1 : ℝ) 1) :
    let r := Real.sqrt (1 - t ^ 2)
    let J := selfWJCoeffB r • b + selfWJCoeffV r • v
    selfPairLeft 0 t 0 J (selfLAM b v t) (selfPairDOne b v t)
      (selfPairD b v t) (selfPairP b v t) x y x' =
      selfLAZeroHigh b v F X t (-selfAKTrace O) (selfAKSym O) (selfAKSkew O) := by
  intro r J
  have h := self_la_zero_form 0 0 (selfPairD b v t) X O hX hy
  simp only [zero_sub, zero_add] at h
  simp only [selfPairLeft, Nat.cast_zero, mul_zero, zero_add, zero_div, zero_smul, sub_zero,
    add_zero]
  rw [self_la_zero_form _ _ _ F O hx hy, h, self_la_coefficients b v ht]
  rfl

/-- Subtract the constant frame before estimating the varying term of (EC6). -/
theorem self_la_zero_sub (b v F X : 𝔽) (t h h₀ : ℝ) (S N S₀ : 𝕄) :
    selfLAZeroHigh b v F X t (-h) S N - selfLAZeroHigh b v F X t (-h₀) S₀ 0 =
      selfLAZeroHigh b v F X t (h₀ - h) (S - S₀) N := by
  simp only [selfLAZeroHigh, selfLAZeroRow, map_sub, map_zero, LinearMap.zero_apply,
    LinearMap.sub_apply, inner_sub_right, inner_zero_right]
  ring

end HarmonicMap
