module

public import HarmonicMap.Defs.SelfLV
import Mathlib.Tactic.Module

/-!
# The column coefficients of (6A.3)

III.6B.3 of `main.tex`. Separate each direction before
applying the matrix inequality. The two derivative
entries share the same vector D.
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

local notation "𝓧" => (ℝ × 𝕄 × 𝕄 × 𝕄 × 𝕄 × 𝕄)

/-- The five scalar multipliers in the varying source. -/
theorem self_lv_vectors (b v : 𝔽) (t : ℝ) :
    selfLAU b v t = selfLFU 1 0 t • b + selfLFU 0 1 t • v ∧
    selfLAM b v t = selfLFM 1 0 t • b + selfLFM 0 1 t • v ∧
    selfLAH b v t = selfLVH 1 0 t • b + selfLVH 0 1 t • v ∧
    selfLDA b v t = selfLVA 1 0 t • b + selfLVA 0 1 t • v ∧
    selfPairD b v t = selfLFD 1 0 t • b + selfLFD 0 1 t • v := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · simp [selfLAU, selfLFU]
  · simp [selfLAM, selfLFM]
  · unfold selfLAH selfPairDOne selfPairP selfLVH
    module
  · unfold selfLDA selfPairDOne selfPairP selfLVA selfPairD selfLFD
    module
  · simp [selfPairD, selfLFD]

end HarmonicMap
