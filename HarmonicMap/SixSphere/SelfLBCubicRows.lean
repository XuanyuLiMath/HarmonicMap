module

public import HarmonicMap.SixSphere.SelfLBRows
public import HarmonicMap.SixSphere.SelfLBCross
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# The last row of (TM) at degree two

III.6A.5 of `main.tex`. Compute the three tests of the lowering cubic.
The raising and lowering parts of its normal correction are retained
until the subtraction in (EC5).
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

/-- The normal correction to the product and first contraction. -/
theorem self_lb_cubic_normal (S : 𝕄) (hs : Sᵀ = S) (ht : S.trace = 0) (a : 𝔽) (y : 𝓑) :
    4 * Real.sqrt 6 * ⟪sphereMul 5 a (selfLAQuadratic S), selfModeContract y⟫ =
      6 / 5 * selfLBA S a y + 10 * selfLBL S a y := by
  have h : selfLAQuadratic S ∈ sphericalHarmonic 5 2 := harmonicProj_mem _ _ _
  have he : sphereMul 5 a (selfLAQuadratic S) =
      dirStep 5 3 a (selfLAQuadratic S) + dirStep 5 1 a (selfLAQuadratic S) :=
    (sphereMul_eq_dirStep_add (l := 1) a h).1
  rw [he, inner_add_left, self_la_quadratic_step S hs ht, real_inner_smul_left]
  linear_combination 4 * self_lb_upper S hs ht a y + self_lb_lower S hs ht a y

/-- The reversed adjacent pairing against the degree-three coefficient. -/
theorem self_lb_cubic_rows (S : 𝕄) (hs : Sᵀ = S) (ht : S.trace = 0) (J d e : 𝔽) {y : 𝓑}
    (hy : ∀ k, y k ∈ sphericalHarmonic 5 2) :
    Real.sqrt 3 * selfModeInteraction J d e y (selfLBCubic S) =
      selfLBA S J y / 5 - selfLBB S J y + 9 * selfLBL S J y +
      6 / 5 * selfLBA S d y +
      3 * (selfLBA S e y - 2 * selfLBB S e y + 3 * selfLBL S e y) := by
  have h : Real.sqrt 3 * ⟪selfModeContract (selfLBCubic S), selfModeAxis e y⟫ =
      3 * ⟪selfModeContract (selfLBField S), selfModeAxis e y⟫ := by
    rw [(self_lb_cubic S hs ht).1, (self_lb_sym S hs ht).1,
      real_inner_smul_left, real_inner_smul_left, ← mul_assoc, ← mul_assoc,
      Real.mul_self_sqrt (by norm_num), mul_assoc]
  rw [selfModeInteraction, mul_add, mul_add, h, self_lb_cubic_product S hs ht,
    self_lb_cubic_axis S hs ht, self_lb_cubic_normal S hs ht, self_lb_cubic_normal S hs ht,
    self_lb_product S J hy, self_lb_first S hs ht e hy, self_lb_second S hs ht]
  ring

end HarmonicMap
