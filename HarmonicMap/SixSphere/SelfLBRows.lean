module

public import HarmonicMap.SixSphere.SelfLBSym
public import HarmonicMap.SixSphere.SelfLBLower
public import HarmonicMap.SixSphere.SelfLBAxial
import Mathlib.Tactic.LinearCombination

/-!
# The first column of (TM) at degree one

III.6A.5 of `main.tex`. Pair a normalized symmetric field with an
arbitrary quadratic in all three terms of the adjacent interaction.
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

/-- The first contraction contributes the coefficients 1, −2 and 3. -/
theorem self_lb_first (S : 𝕄) (hs : Sᵀ = S) (ht : S.trace = 0) (a : 𝔽) {y : 𝓑}
    (hy : ∀ k, y k ∈ sphericalHarmonic 5 2) :
    ⟪selfModeContract (selfLBField S), selfModeAxis a y⟫ =
      selfLBA S a y - 2 * selfLBB S a y + 3 * selfLBL S a y := by
  have h : selfLAQuadratic S ∈ sphericalHarmonic 5 2 := harmonicProj_mem _ _ _
  have hp := self_lb_sym_product S hs ht a y
  rw [self_lb_product S a hy] at hp
  rw [(self_lb_sym S hs ht).1, real_inner_smul_left, self_lb_axial a h hy,
    self_la_quadratic_step S hs ht, real_inner_smul_left]
  linear_combination 10 * self_lb_upper S hs ht a y + (1 / 2) * self_lb_lower S hs ht a y +
    2 * hp

/-- The second contraction lies entirely in the lowering coordinate. -/
theorem self_lb_second (S : 𝕄) (hs : Sᵀ = S) (ht : S.trace = 0) (a : 𝔽) (y : 𝓑) :
    ⟪selfModeContract y, selfModeAxis a (selfLBField S)⟫ = 10 * selfLBL S a y := by
  rw [self_lb_field_axis, hs, real_inner_comm, real_inner_smul_left]
  exact self_lb_lower S hs ht a y

/-- Three independent vector coefficients acting on the linear symmetric input. -/
theorem self_lb_rows (S : 𝕄) (hs : Sᵀ = S) (ht : S.trace = 0) (J d e : 𝔽) {y : 𝓑}
    (hy : ∀ k, y k ∈ sphericalHarmonic 5 2) :
    selfModeInteraction J d e (selfLBField S) y =
      selfLBA S J y + selfLBB S J y + selfLBL S J y +
      (selfLBA S d y - 2 * selfLBB S d y + 3 * selfLBL S d y) + 10 * selfLBL S e y := by
  rw [selfModeInteraction, self_lb_product S J hy, self_lb_first S hs ht d hy,
    self_lb_second S hs ht]

end HarmonicMap
