module

public import HarmonicMap.SixSphere.SelfLBFull
public import HarmonicMap.SixSphere.SelfLBScale
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Derivative placement for the variable linear field

III.6A.5 of `main.tex`. Put the derivative on the quadratic in both
adjacent pairs. This gives the dual coefficients and the explicit
pairing against the derivative in (6A.3).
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

/-- The signed variable pair. The two derivative terms use opposite signs in H and L. -/
theorem self_lb_variable (O : 𝕄) {x : 𝓑}
    (hx : ∀ k, ⇑(x k) =ᵐ[σ] fun η => toEuclideanLin O (η : 𝔽) k)
    (J M d D P : 𝔽) (t c : ℝ) {y Y : 𝓑} (hy : ∀ k, y k ∈ sphericalHarmonic 5 2)
    (hY : ∀ k, Y k ∈ sphericalHarmonic 5 2) :
    let S := selfAKSym O
    let N := selfAKSkew O
    let h := -selfAKTrace O
    let C := selfLBCubic S
    let H := (4 : ℝ) • d + P
    let K := (12 : ℝ) • d - P
    selfPairRight 1 t 0 J M d D P x y Y - selfPairLeft 2 t 0 J M d D P y (c • C) Y =
      selfLBFull S N h (J + M) M H c (c • K) y +
      selfLBFull S N h 0 0 ((-(2 * t)) • D) c ((2 * t * c) • D) Y := by
  intro S N h C H K
  have h₁ : selfPairRight 1 t 0 J M d D P x y Y =
      selfModeInteraction J (M - H) (M + H) x y -
        2 * t * selfModeInteraction 0 (-D) D x Y := by
    norm_num [selfPairRight, H]
  have h₂ : selfPairLeft 2 t 0 J M d D P y (c • C) Y =
      selfModeInteraction J (M - K) (M + K) y (c • C) +
        2 * t * selfModeInteraction 0 (-D) D Y (c • C) := by
    norm_num [selfPairLeft, K]
  have hp : selfModeInteraction J (M - K) (M + K) y (c • C) =
      selfModeInteraction (c • J) (c • M - c • K) (c • M + c • K) y C := by
    simpa only [zero_smul, zero_mul, sub_zero] using self_lb_correct J M K D c 0 y C
  have hd := self_lb_full O hx 0 0 ((-(2 * t)) • D) c ((2 * t * c) • D) hY
  simp only [zero_sub, zero_add, smul_zero, self_lb_skew_scale] at hd
  rw [h₁, h₂, hp, self_lb_scale 0, ← self_lb_full O hx J M H c (c • K) hy, ← hd]
  unfold C S
  ring

end HarmonicMap
