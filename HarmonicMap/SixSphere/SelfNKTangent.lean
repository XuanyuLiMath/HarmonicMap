module

public import HarmonicMap.Defs.SelfNK
public import HarmonicMap.SixSphere.SelfNJWeights
import Mathlib.Tactic.Ring

/-!
# The tangent block of products

III.7B.5 of `main.tex`. The first input is the dual source. The
second input always comes from the minimizing shift.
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

/-- Ordered contributions of b and v to the tangent pairing. -/
theorem self_nk_tangent (S T : 𝕄) (b v : 𝔽) (p q : ℝ × ℝ)
    (j₁ j₂ : 𝓡) (t : ℝ) :
    let J := fun f : 𝓡 → ℝ → ℝ => f j₁ t • b + f j₂ t • v
    selfNITangent S T (p.1 • b + q.1 • v) (J selfNGValue) -
      t * selfNITangent S T (p.2 • b + q.2 • v) (J selfNGDeriv) =
    selfNKBlock b v (selfNITangent S T) (selfNJWeights p t) (selfNJWeights q t) j₁ j₂ := by
  intro J
  simp only [selfNKBlock, ← self_nj_weights, selfNITangent, J, map_add, map_smul,
    inner_add_left, inner_add_right, real_inner_smul_left, real_inner_smul_right]
  ring

end HarmonicMap
