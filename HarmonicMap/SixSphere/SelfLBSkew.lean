module

public import HarmonicMap.Defs.SelfLB
import HarmonicMap.SixSphere.SelfLBField
import HarmonicMap.SixSphere.SelfLBProduct
import HarmonicMap.SixSphere.SelfLACoordinates
import HarmonicMap.SixSphere.SelfWGLinear
import Mathlib.Analysis.InnerProductSpace.Adjoint
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity

/-!
# The skew row in the interaction with the quadratic field

III.6A.5 of `main.tex`. The normal component vanishes for a skew
matrix. Transposition reverses the sign of the axial component,
giving a positive multiple of the lowering test.
-/

open MeasureTheory Matrix
open scoped RealInnerProductSpace

public section

namespace HarmonicMap

local notation "𝔽" => EuclideanSpace ℝ (Fin 6)
local notation "σ" => sphereMeasure 𝔽
local notation "𝓛" => Lp ℝ 2 σ
local notation "𝓑" => (Fin 6 → 𝓛)
local notation "𝕄" => Matrix (Fin 6) (Fin 6) ℝ

private theorem lb_skew_normal (N : 𝕄) (hn : Nᵀ = -N) :
    selfModeContract (selfLBField N) = 0 := by
  apply Lp.ext
  filter_upwards [self_lb_field_normal N, Lp.coeFn_zero ℝ 2 σ] with η he hz
  have h := LinearMap.adjoint_inner_left (toEuclideanLin N) (η : 𝔽) (η : 𝔽)
  rw [← toEuclideanLin_conjTranspose_eq_adjoint, conjTranspose_eq_transpose_of_trivial,
    hn, map_neg, LinearMap.neg_apply, inner_neg_left, real_inner_comm (η : 𝔽)] at h
  rw [he, hz, Pi.zero_apply]
  exact mul_eq_zero_of_right _ (by linarith only [h])

private theorem lb_skew_axis (N : 𝕄) (hn : Nᵀ = -N) (a : 𝔽) (y : 𝓑) :
    ⟪selfModeContract y, selfModeAxis a (selfLBField N)⟫ = 5 * selfLBL N a y := by
  have hneg (b : 𝔽) : selfLALinear (-b) = -selfLALinear b := by
    simpa only [selfLALinear, neg_one_smul, zero_smul, add_zero] using self_wg_linear_add b b (-1) 0
  have h : selfLALinear (toEuclideanLin N a) ∈ sphericalHarmonic 5 1 := (self_wh_six_lift _).1
  have hv : (selfModeV 2)⁻¹ = Real.sqrt 6 / Real.sqrt 5 := by
    rw [show selfModeV 2 = Real.sqrt (5 / 6) by norm_num [selfModeV],
      Real.sqrt_div (by norm_num : (0 : ℝ) ≤ 5), inv_div]
  rw [self_lb_field_axis, hn, map_neg, LinearMap.neg_apply, hneg, real_inner_comm,
    real_inner_smul_left, inner_neg_left, self_lb_contract h, selfLBL, (self_la_skew N hn a).2,
    selfLBLower, real_inner_smul_left, real_inner_smul_right, hv]
  have hf : Real.sqrt 5 ≠ 0 := by positivity
  field_simp
  rw [Real.sq_sqrt (by norm_num)]

/-- The skew input contributes only the tangential and lowering tests of the quadratic field. -/
theorem self_lb_skew (N : 𝕄) (hn : Nᵀ = -N) (J d e : 𝔽) {y : 𝓑}
    (hy : ∀ k, y k ∈ sphericalHarmonic 5 2) :
    selfModeInteraction J d e (selfLBField N) y =
      selfLBB N J y + selfLBL N J y + 5 * selfLBL N e y := by
  rw [selfModeInteraction, self_lb_product N J hy, lb_skew_normal N hn,
    inner_zero_left, add_zero, lb_skew_axis N hn, selfLBA, (self_la_skew N hn J).1,
    inner_zero_left, zero_add]

end HarmonicMap
