module

public import HarmonicMap.Defs.SelfNK
public import HarmonicMap.SixSphere.SelfNJWeights
import Mathlib.Tactic.Ring

/-!
# The two lowering products

III.7B.5 of `main.tex`. Keep the fixed matrix S in the second term
and differentiate only the minimizing coefficients.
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

/-- A lowering row, including both scalar and matrix coefficients of the shift. -/
theorem self_nk_line (S : 𝕄) (b v : 𝔽) (L : 𝔽 →ₗ[ℝ] 𝔽) (p q : ℝ × ℝ)
    (u₁ u₂ v₁ v₂ : 𝓡) (t : ℝ) :
    let Y := fun f : 𝓡 → ℝ → ℝ => f u₁ t • b + f u₂ t • v +
      toEuclideanLin S (f v₁ t • b + f v₂ t • v)
    ⟪L (p.1 • b + q.1 • v), Y selfNGValue⟫ -
      t * ⟪L (p.2 • b + q.2 • v), Y selfNGDeriv⟫ =
    selfNKLine S b v L (selfNJWeights p t) (selfNJWeights q t) u₁ u₂ v₁ v₂ := by
  intro Y
  simp only [selfNKLine, selfNKBlock, ← self_nj_weights, Y, map_add, map_smul,
    inner_add_left, inner_add_right, real_inner_smul_left, real_inner_smul_right]
  ring

end HarmonicMap
