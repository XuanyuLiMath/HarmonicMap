module

public import HarmonicMap.SixSphere.SelfLASteps
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# The lowering coordinates in (EC4)

III.6A.3 of `main.tex`. Our linear harmonics have norm |a|/√6. Thus
the coefficients 1/(2√5) and −1/√5 below give the normalized vectors
Sa/√120 and −Na/√30.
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

private theorem la_v : Real.sqrt 6 / selfModeV 2 = 6 / Real.sqrt 5 := by
  have h : selfModeV 2 = Real.sqrt 5 / Real.sqrt 6 := by
    unfold selfModeV
    rw [← Real.sqrt_div (by norm_num)]
    norm_num
  rw [h, div_div_eq_mul_div, Real.mul_self_sqrt (by norm_num)]

/-- The upper component and the linear trace for a symmetric input. -/
theorem self_la_symmetric (M : 𝕄) (hm : Mᵀ = M) (ht : M.trace = 0) (a : 𝔽) :
    selfLARaise M a = (Real.sqrt 6 / selfModeU 2) • dirStep 5 3 a (selfLAQuadratic M) ∧
    selfLALower M a = (1 / (2 * Real.sqrt 5)) • selfLALinear (toEuclideanLin M a) := by
  obtain ⟨he, hl⟩ := self_la_steps M a (φ := selfLAQuadratic M)
    (self_multiplier_projection M hm ht).1
  refine ⟨he, ?_⟩
  rw [hl, la_v, self_la_quadratic_step M hm ht, ← sub_smul, smul_smul]
  congr 1
  ring

/-- A skew input has no cubic part and its linear trace has the opposite sign. -/
theorem self_la_skew (N : 𝕄) (hn : Nᵀ = -N) (a : 𝔽) :
    selfLARaise N a = 0 ∧ selfLALower N a = (-1 / Real.sqrt 5) •
      selfLALinear (toEuclideanLin N a) := by
  have hφ : ⇑(0 : 𝓛) =ᵐ[σ] fun η => ⟪(η : 𝔽), toEuclideanLin N η⟫ := by
    filter_upwards [Lp.coeFn_zero ℝ 2 σ] with η hz
    have h := LinearMap.adjoint_inner_left (toEuclideanLin N) (η : 𝔽) (η : 𝔽)
    rw [← toEuclideanLin_conjTranspose_eq_adjoint, conjTranspose_eq_transpose_of_trivial,
      hn, map_neg, LinearMap.neg_apply, inner_neg_left, real_inner_comm (η : 𝔽)] at h
    rw [hz, Pi.zero_apply]
    linarith only [h]
  obtain ⟨he, hl⟩ := self_la_steps N a hφ
  constructor
  · rw [he, map_zero, smul_zero]
  · rw [hl, la_v, map_zero, zero_sub, smul_neg, smul_smul, ← neg_smul]
    congr 1
    ring

end HarmonicMap
