module

public import HarmonicMap.Defs.SelfNT
import Mathlib.Analysis.InnerProductSpace.Adjoint
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith

/-!
# The direct coefficients at degree seven

III.7B.8 of `main.tex`. Combine the low row with
each direct product while retaining the sign of the lowering
component.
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

/-- Collect only the direct terms of the symmetric source. -/
theorem self_nu_fold_r (S : 𝕄) (b v : 𝔽) (x : 𝓡) (R U A B : 𝓒)
    (T : 𝕄) (ht : Tᵀ = T) :
    selfNTR S b v x R U A B T =
      selfNTLow b v (selfNRA x R) T + selfNTBlock b v (selfNTShift S) U T +
        selfNTBlock b v (selfNIRaise S) A T + selfNTBlock b v (selfNITangent S) B T := by
  have h (p q : 𝔽) : selfNTDirect T p q = ⟪p, toEuclideanLin T q⟫ := by
    unfold selfNTDirect
    rw [← LinearMap.adjoint_inner_right, ← toEuclideanLin_conjTranspose_eq_adjoint,
      conjTranspose_eq_transpose_of_trivial, ht]
  have h' : selfNTDirect T v b = ⟪b, toEuclideanLin T v⟫ := real_inner_comm _ _
  simp only [selfNTR, selfNTLow, selfNTBlock, selfNRA, h', h b b, h b v, h v v]
  ring

/-- Collect only the direct terms of the skew source. -/
theorem self_nu_fold_n (S : 𝕄) (b v : 𝔽) (y : ℝ) (L V D : 𝓒)
    (N : 𝕄) (hn : Nᵀ = -N) :
    selfNTN S b v y L V D N =
      selfNRSkew y L * ⟪b, toEuclideanLin N v⟫ - selfNTBlock b v (selfNTShift S) V N +
        selfNTBlock b v (selfNISkew S) D N := by
  have h (p q : 𝔽) : selfNTDirect N p q = -⟪p, toEuclideanLin N q⟫ := by
    unfold selfNTDirect
    rw [← LinearMap.adjoint_inner_right, ← toEuclideanLin_conjTranspose_eq_adjoint,
      conjTranspose_eq_transpose_of_trivial, hn, map_neg, LinearMap.neg_apply,
      inner_neg_right]
  have hz (p : 𝔽) : selfNTDirect N p p = 0 := by
    have he : selfNTDirect N p p = ⟪p, toEuclideanLin N p⟫ := real_inner_comm _ _
    linarith only [he, h p p]
  have h' : selfNTDirect N v b = ⟪b, toEuclideanLin N v⟫ := real_inner_comm _ _
  simp only [selfNTN, selfNTBlock, selfNRSkew, hz, h', h b v]
  ring

end HarmonicMap
