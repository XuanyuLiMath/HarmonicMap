module

public import HarmonicMap.SixSphere.SelfLBFull
public import HarmonicMap.SixSphere.SelfLBScale
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Derivative placement for the constant linear field

III.6A.5 of `main.tex`. Take the left placement at degree one and the
right placement at degree two. The derivative of the cubic weight
enters the same vector L as its zeroth order part.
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

/-- The signed constant pair, with c the cubic multiplier and r its weighted derivative. -/
theorem self_lb_constant (O : 𝕄) {x : 𝓑}
    (hx : ∀ k, ⇑(x k) =ᵐ[σ] fun η => toEuclideanLin O (η : 𝔽) k)
    (J M d D P : 𝔽) (t c r : ℝ) {y : 𝓑} (hy : ∀ k, y k ∈ sphericalHarmonic 5 2) :
    let C := selfLBCubic (selfAKSym O)
    let H := (10 : ℝ) • d - P
    let K := (6 : ℝ) • d + P
    let L := c • K - (2 * t * r) • D
    selfPairLeft 1 t 0 J M d D P x y 0 - selfPairRight 2 t 0 J M d D P y (c • C) (r • C) =
      selfLBFull (selfAKSym O) (selfAKSkew O) (-selfAKTrace O) (J + M) M H c L y := by
  intro C H K L
  have h₁ : selfPairLeft 1 t 0 J M d D P x y 0 = selfModeInteraction J (M - H) (M + H) x y := by
    norm_num [selfPairLeft, self_mode_zero_left, H]
  have h₂ : selfPairRight 2 t 0 J M d D P y (c • C) (r • C) =
      selfModeInteraction (c • J) (c • M - L) (c • M + L) y C := by
    have he : selfPairRight 2 t 0 J M d D P y (c • C) (r • C) =
        selfModeInteraction J (M - K) (M + K) y (c • C) -
          2 * t * selfModeInteraction 0 (-D) D y (r • C) := by
      norm_num [selfPairRight, K]
    rw [he, self_lb_scale 0, ← mul_assoc]
    exact self_lb_correct J M K D c (2 * t * r) y C
  rw [h₁, h₂]
  exact self_lb_full O hx J M H c L hy

end HarmonicMap
