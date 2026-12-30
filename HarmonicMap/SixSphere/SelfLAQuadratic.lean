module

public import HarmonicMap.Defs.SelfLAProduct
public import HarmonicMap.SixSphere.SelfMultiplierProjection
public import HarmonicMap.SixSphere.SelfAKMixed
public import HarmonicMap.SixSphere.SelfWHSixLift
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Removing the trace from the cubic product

III.6A.3 of `main.tex`. A trace-free quadratic gives the lowering
coordinate by directional differentiation. Its inner product with a
second quadratic only uses the fourth moment.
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

/-- The lower trace of the product of a linear and a trace-free quadratic. -/
theorem self_la_quadratic_step (M : 𝕄) (hm : Mᵀ = M) (ht : M.trace = 0) (a : 𝔽) :
    dirStep 5 1 a (selfLAQuadratic M) = (1 / 4 : ℝ) • selfLALinear (toEuclideanLin M a) := by
  apply Lp.ext
  filter_upwards [(self_multiplier_projection M hm ht).2 a,
    Lp.coeFn_smul (1 / 4 : ℝ) (selfLALinear (toEuclideanLin M a)),
    (self_wh_six_lift (toEuclideanLin M a)).2.1] with η h₁ h₂ h₃
  have he : ⟪a, toEuclideanLin M (η : 𝔽)⟫ = ⟪(η : 𝔽), toEuclideanLin M a⟫ := by
    rw [← LinearMap.adjoint_inner_left, ← Matrix.toEuclideanLin_conjTranspose_eq_adjoint,
      conjTranspose_eq_transpose_of_trivial, hm, real_inner_comm]
  change dirStep 5 1 a (selfLAQuadratic M) η = ⟪a, toEuclideanLin M (η : 𝔽)⟫ / 4 at h₁
  change selfLALinear (toEuclideanLin M a) η = _ at h₃
  rw [h₁, h₂, Pi.smul_apply, smul_eq_mul, he, h₃]
  ring

/-- Pair two unnormalized quadratics by the Frobenius product. -/
theorem self_la_quadratic_pair (M R : 𝕄) (hm : Mᵀ = M) (ht : M.trace = 0)
    (hr : Rᵀ = R) (hu : R.trace = 0) :
    ⟪selfLAQuadratic M, selfLAQuadratic R⟫ = (M * Rᵀ).trace / 24 := by
  rw [inner_eq_integral_of_aeeq (selfLAQuadratic M) (selfLAQuadratic R)
    (self_multiplier_projection M hm ht).1 (self_multiplier_projection R hr hu).1,
    ← self_ak_quadratic M R hm ht hr hu, ← integral_div]
  apply integral_congr_ae
  filter_upwards with η
  have h : Real.sqrt 24 * Real.sqrt 24 = 24 := Real.mul_self_sqrt (by norm_num)
  rw [mul_mul_mul_comm (Real.sqrt 24) _ (Real.sqrt 24), h]
  ring

end HarmonicMap
