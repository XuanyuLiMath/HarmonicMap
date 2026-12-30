module

public import HarmonicMap.SixSphere.SelfLBProduct
public import HarmonicMap.SixSphere.SelfLBField
public import HarmonicMap.SixSphere.SelfLACoordinates
public import HarmonicMap.SixSphere.SelfLAProductPair
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity

/-!
# Lowering and raising tests for the linear coefficient

III.6A.5 of `main.tex`. The constants in the two scalar projections
are the squares of the contraction factors at degree two.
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

/-- Testing against an ordinary vector reproduces the Euclidean pairing. -/
theorem self_lb_y (v w : 𝔽) {y : 𝓑} (hy : selfLBLower y = Real.sqrt 6 • selfLALinear w) :
    selfLBY v y = ⟪v, w⟫ := by
  rw [selfLBY, hy, real_inner_smul_left, real_inner_smul_right, self_la_linear_pair,
    ← mul_assoc, Real.mul_self_sqrt (by norm_num)]
  ring

/-- The raising contraction of a symmetric input contributes three tenths. -/
theorem self_lb_upper (S : 𝕄) (hs : Sᵀ = S) (ht : S.trace = 0) (a : 𝔽) (y : 𝓑) :
    Real.sqrt 6 * ⟪dirStep 5 3 a (selfLAQuadratic S), selfModeContract y⟫ =
      3 / 10 * selfLBA S a y := by
  have h := dirStep_mem (d := 5) 3 a (selfLAQuadratic S)
  have hu : selfModeU 2 ^ 2 = 3 / 10 := by
    unfold selfModeU
    rw [Real.sq_sqrt (by norm_num)]
    norm_num
  have hp : selfModeU 2 ≠ 0 := by unfold selfModeU; positivity
  rw [selfLBA, (self_la_symmetric S hs ht a).1, selfLBUpper, self_lb_contract h,
    real_inner_smul_left, real_inner_smul_right, ← hu]
  field_simp

/-- The lowering projection of the linear field and its normalization. -/
theorem self_lb_lower (S : 𝕄) (hs : Sᵀ = S) (ht : S.trace = 0) (a : 𝔽) (y : 𝓑) :
    Real.sqrt 6 * ⟪selfLALinear (toEuclideanLin S a), selfModeContract y⟫ =
      10 * selfLBL S a y := by
  have h : selfLALinear (toEuclideanLin S a) ∈ sphericalHarmonic 5 1 :=
    (self_wh_six_lift _).1
  have hv : (selfModeV 2)⁻¹ = Real.sqrt 6 / Real.sqrt 5 := by
    rw [show selfModeV 2 = Real.sqrt (5 / 6) by norm_num [selfModeV],
      Real.sqrt_div (by norm_num : (0 : ℝ) ≤ 5), inv_div]
  rw [selfLBL, (self_la_symmetric S hs ht a).2, selfLBLower, self_lb_contract h,
    real_inner_smul_left, real_inner_smul_right, hv]
  have hf : Real.sqrt 5 ≠ 0 := by positivity
  field_simp
  rw [Real.sq_sqrt (by norm_num)]
  ring

end HarmonicMap
