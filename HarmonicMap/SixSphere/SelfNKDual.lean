module

public import HarmonicMap.Defs.SelfNJ
public import HarmonicMap.SixSphere.SelfLVVectors
import Mathlib.Tactic.Module

/-!
# The dual coefficients on the quadratic

III.7B.5 of `main.tex`. Insert the two inputs into H and A with
the weighted derivative on the minimizing shift.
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

/-- The undifferentiated parts of H and A in III.7B.5. -/
theorem self_nk_dual (b v : 𝔽) (t : ℝ) :
    selfLAHDual b v t = selfNJH 1 0 t • b + selfNJH 0 1 t • v ∧
    selfLDADual b v t = selfNJA 1 0 t • b + selfNJA 0 1 t • v := by
  dsimp only [selfLAHDual, selfLDADual, selfNJH, selfNJA, selfPairDOne, selfPairP]
  constructor <;> module

end HarmonicMap
