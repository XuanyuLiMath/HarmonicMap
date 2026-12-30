module

public import HarmonicMap.SixSphere.SelfNUFold
import Mathlib.Tactic.Ring

/-!
# Regrouping the signed matrix sources

III.7B.7–8 of `main.tex`. Use symmetry only after
the two mixed products have been formed. The ordered coefficients
of the shifted terms remain distinct.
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
local notation "𝓒" => (ℝ × ℝ × ℝ × ℝ)
local notation "𝓟" => (Fin 6 → Fin 6 → 𝕄)

private theorem nt_raise (S T : 𝕄) (x y : 𝔽) :
    selfNIRaise S T x y = (T * Sᵀ).trace * ⟪x, y⟫ / 12 +
      selfNTShift S T y x / 6 - selfNTShift S T x y / 24 := by
  unfold selfNIRaise selfNTShift
  rw [real_inner_comm (toEuclideanLin T y) (toEuclideanLin S x),
    real_inner_comm (toEuclideanLin T x) (toEuclideanLin S y)]

private theorem nt_tangent (S T : 𝕄) (x y : 𝔽) :
    selfNITangent S T x y = (T * Sᵀ).trace * ⟪x, y⟫ / 24 -
      selfNTShift S T y x / 24 - selfNTShift S T x y / 120 := by
  unfold selfNITangent selfNTShift
  rw [real_inner_comm (toEuclideanLin T y) (toEuclideanLin S x),
    real_inner_comm (toEuclideanLin T x) (toEuclideanLin S y)]

private theorem nt_skew (S N : 𝕄) (x y : 𝔽) :
    selfNISkew S N x y = selfNTShift S N y x / 8 - selfNTShift S N x y / 40 := by
  unfold selfNISkew selfNTShift
  rw [real_inner_comm (toEuclideanLin N y) (toEuclideanLin S x),
    real_inner_comm (toEuclideanLin N x) (toEuclideanLin S y)]

/-- The a, f and w coefficients of a symmetric test in (FI15–16). -/
theorem self_nt_group_r (S : 𝕄) (b v : 𝔽) (x : 𝓡) (R U A B : 𝓒)
    (T : 𝕄) (ht : Tᵀ = T) :
    selfNTR S b v x R U A B T =
      selfNTSym S b v (selfNRA x R) (selfNRF U A B) (selfNRW A B) T := by
  rw [self_nu_fold_r S b v x R U A B T ht]
  simp only [selfNTSym, selfNTBlock, nt_raise, nt_tangent, real_inner_self_eq_norm_sq,
    real_inner_comm b v, selfNRF, selfNRW]
  ring

/-- The a and f coefficients of a skew test in (FI15–16). -/
theorem self_nt_group_n (S : 𝕄) (b v : 𝔽) (y : ℝ) (L V D : 𝓒)
    (N : 𝕄) (hn : Nᵀ = -N) :
    selfNTN S b v y L V D N =
      selfNTSkew S b v (selfNRSkew y L) (selfNRSkewF V D) N := by
  rw [self_nu_fold_n S b v y L V D N hn]
  simp only [selfNTSkew, selfNTBlock, nt_skew, selfNRSkewF]
  ring

end HarmonicMap
