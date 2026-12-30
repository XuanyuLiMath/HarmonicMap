module

public import HarmonicMap.Defs.SelfMS
public import HarmonicMap.SixSphere.SelfAKDiagonalSplit
public import HarmonicMap.SixSphere.SelfLBGamma
import Mathlib.Tactic.FunProp

/-!
# Continuity of the fixed radial coefficients

III.6B.4 of `main.tex`. Use the weighted derivative of ν to avoid a pole
at either end of the height interval.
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

local notation "𝓦" => (ℝ × 𝕄 × 𝕄)

/-- Radial data used on both sides of the two transfers. -/
theorem self_ms_continuous (b v : 𝔽) :
    Continuous (selfLAU b v) ∧ Continuous (selfLAM b v) ∧ Continuous selfLCNu ∧
    Continuous (selfLAG b v) ∧ Continuous (selfLAGDual b v) ∧
    Continuous (selfMSLowD b v) ∧ Continuous (fun t => (-2 : ℝ) • selfMSDT b t) ∧
    Continuous (fun t => (selfLAH b v t, selfLDA b v t)) ∧
    Continuous (fun t => (selfLAHDual b v t, selfLDADual b v t)) ∧
    Continuous (selfMSHighD b v) ∧ Continuous (selfMSHighT b v) := by
  have hν : Continuous selfLCNu := continuous_const.mul self_ak_ratio.1
  have hν' : Continuous selfLCNuT := continuous_const.mul self_lb_gamma.2.2.1
  have hd : Continuous (selfPairDOne b v) := by unfold selfPairDOne; fun_prop
  have hD : Continuous (selfPairD b v) := by unfold selfPairD; fun_prop
  have hP : Continuous (selfPairP b v) := by unfold selfPairP; fun_prop
  have hT : Continuous (selfMSDT b) := by unfold selfMSDT; fun_prop
  refine ⟨?_, ?_, hν, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · unfold selfLAU selfLAUB selfLAUV
    fun_prop
  · unfold selfLAM selfOCFiveMB selfOCFiveMV
    fun_prop
  · unfold selfLAG
    fun_prop
  · unfold selfLAGDual
    fun_prop
  · unfold selfMSLowD
    fun_prop
  · fun_prop
  · unfold selfLAH selfLDA
    fun_prop
  · unfold selfLAHDual selfLDADual
    fun_prop
  · unfold selfMSHighD
    fun_prop
  · unfold selfMSHighT
    fun_prop

end HarmonicMap
