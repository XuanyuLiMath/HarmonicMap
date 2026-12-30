module

public import HarmonicMap.Defs.SelfLG
import Mathlib.Tactic.FunProp

/-!
# Continuity of the radial potentials

III.6B.1 and III.6C.1 of `main.tex`. The potentials are polynomials in r,
including at the two end points of the height interval.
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


/-- The unscaled potential is continuous on the entire real line. -/
theorem self_lg_continuous (i j k d B V : ℝ) :
    Continuous (selfLGPotential i j k d B V) := by
  have hc : Continuous (selfLGC i j k B V) := by
    unfold selfLGC selfLAUB selfLAUV selfOCFiveMB selfOCFiveMV
    fun_prop
  have hp : Continuous (selfLGPrime i j k B V) := by
    unfold selfLGPrime
    fun_prop
  unfold selfLGPotential
  fun_prop

end HarmonicMap
