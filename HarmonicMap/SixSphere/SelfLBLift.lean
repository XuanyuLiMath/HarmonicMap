module

public import HarmonicMap.SixSphere.SelfLBLower
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# The Euclidean lowering sources

III.6A.5 of `main.tex`. Reinsert the normalized linear profile in
the lowering row. The order of the input and test vectors is fixed
by the scalar pairing in (EV9).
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

private theorem lb_radicals :
    Real.sqrt 120 = 2 * Real.sqrt 5 * Real.sqrt 6 ∧
      Real.sqrt 30 = Real.sqrt 5 * Real.sqrt 6 := by
  have h : Real.sqrt 30 = Real.sqrt 5 * Real.sqrt 6 := by
    rw [← Real.sqrt_mul (by norm_num)]
    norm_num
  refine ⟨?_, h⟩
  rw [mul_assoc, ← h, show (120 : ℝ) = 2 ^ 2 * 30 by norm_num,
    Real.sqrt_mul (by norm_num), Real.sqrt_sq (by norm_num)]

/-- Lowering against a symmetric coefficient, in terms of the normalized linear test. -/
theorem self_lb_lift_sym (S : 𝕄) (hs : Sᵀ = S) (ht : S.trace = 0) (a : 𝔽) (y : 𝓑) :
    selfLBL S a y = selfLBY (toEuclideanLin S a) y / Real.sqrt 120 := by
  rw [selfLBL, (self_la_symmetric S hs ht a).2, selfLBY, real_inner_smul_left,
    real_inner_smul_left, lb_radicals.1, mul_comm (Real.sqrt 6), mul_div_mul_right _
      _ (Real.sqrt_pos.mpr (by norm_num : (0 : ℝ) < 6)).ne']
  ring

/-- Lowering against a skew coefficient. -/
theorem self_lb_lift_skew (N : 𝕄) (hn : Nᵀ = -N) (a : 𝔽) (y : 𝓑) :
    selfLBL N a y = -selfLBY (toEuclideanLin N a) y / Real.sqrt 30 := by
  rw [selfLBL, (self_la_skew N hn a).2, selfLBY, real_inner_smul_left,
    real_inner_smul_left, lb_radicals.2, mul_comm (Real.sqrt 6), ← neg_mul,
    mul_div_mul_right _ _ (Real.sqrt_pos.mpr (by norm_num : (0 : ℝ) < 6)).ne']
  ring

end HarmonicMap
