module

public import HarmonicMap.Defs.SelfLF
public import HarmonicMap.SixSphere.SelfLAZeroForm
public import HarmonicMap.SixSphere.SelfLACoefficients
import Mathlib.Tactic.Ring

/-!
# Differentiating only the linear coefficient

III.6A.4 and III.6B.1 of `main.tex`. Use the second placement in (HT2)
to expose the three rows paired with the full even mean.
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

/-- Subtract the fixed trace and symmetric parts, retaining the full derivative. -/
theorem self_lf_split (b v F : 𝔽) (t h h₀ : ℝ) (S N S₀ : 𝕄) (h' : ℝ) (S' N' : 𝕄) :
    selfLFForm b v F t (-h) S N h' S' N' =
      selfLAZeroLow b v F t h₀ S₀ + selfLFForm b v F t (h₀ - h) (S - S₀) N h' S' N' := by
  simp only [selfLFForm, selfLAZeroLow, selfLAZeroRow, map_sub, map_zero, LinearMap.zero_apply,
    LinearMap.sub_apply, inner_sub_right, inner_zero_right]
  ring

/-- The degree-zero interaction with the derivative on the linear coefficient. -/
theorem self_lf_right (b v F : 𝔽) (O R : 𝕄) {x y Y : 𝓑}
    (hx : ∀ k, ⇑(x k) =ᵐ[σ] fun _ => F k)
    (hy : ∀ k, ⇑(y k) =ᵐ[σ] fun η => toEuclideanLin O (η : 𝔽) k)
    (hY : ∀ k, ⇑(Y k) =ᵐ[σ] fun η => toEuclideanLin R (η : 𝔽) k)
    {t : ℝ} (ht : t ∈ Icc (-1 : ℝ) 1) :
    let r := Real.sqrt (1 - t ^ 2)
    let J := selfWJCoeffB r • b + selfWJCoeffV r • v
    selfPairRight 0 t 0 J (selfLAM b v t) (selfPairDOne b v t)
      (selfPairD b v t) (selfPairP b v t) x y Y =
      selfLFForm b v F t (-selfAKTrace O) (selfAKSym O) (selfAKSkew O)
        (-selfAKTrace R) (selfAKSym R) (selfAKSkew R) := by
  intro r J
  have h := self_la_zero_form 0 0 (selfPairD b v t) F R hx hY
  simp only [zero_sub, zero_add] at h
  simp only [selfPairRight, Nat.cast_zero, mul_zero, zero_add, zero_div, zero_smul, sub_zero]
  rw [self_la_zero_form _ _ _ F O hx hy, h, self_la_coefficients b v ht]
  rfl

end HarmonicMap
