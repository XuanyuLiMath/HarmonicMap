module

public import HarmonicMap.Defs.SelfLC
public import HarmonicMap.SixSphere.SelfLBGamma
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Module
import Mathlib.Tactic.LinearCombination

/-!
# Renormalizing the cubic correction

III.6A.1 and III.6A.5 of `main.tex`. The factors of √3 in (EC5) combine with the
cubic coefficient and its derivative to give V₃ and A₃.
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

/-- The two radial coefficients of (6A.3) and (EV9), respectively. -/
theorem self_lc_weight (t : ℝ) :
    selfLCNu t = -3 * Real.sqrt 3 * selfLBGammaVar t ∧
      selfLCV t = -3 * Real.sqrt 3 * selfLBGamma t := by
  have h : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  unfold selfLCV selfLCNu selfLBGamma selfLBGammaVar
  constructor
  · linear_combination -(selfAKRatio t / 200) * h
  · linear_combination (0.54 - selfAKRatio t / 200) * h

/-- Weighted differentiation of V₃ and ν. -/
theorem self_lc_weight_deriv {t : ℝ} (ht : t ∈ Ioo (-1 : ℝ) 1) :
    HasDerivAt selfLCV ((1 - t ^ 2)⁻¹ * selfLCNuT t) t ∧
    HasDerivAt selfLCNu ((1 - t ^ 2)⁻¹ * selfLCNuT t) t := by
  obtain ⟨h₁, h₂⟩ := self_lb_gamma.2.2.2 t ht
  rw [show selfLCV = fun s => -3 * Real.sqrt 3 * selfLBGamma s from
    funext fun s => (self_lc_weight s).2]
  rw [show selfLCNu = fun s => -3 * Real.sqrt 3 * selfLBGammaVar s from
    funext fun s => (self_lc_weight s).1]
  rw [selfLCNuT, mul_left_comm]
  exact ⟨h₁.const_mul _, h₂.const_mul _⟩

/-- The derivative part of the fixed cubic correction. -/
theorem self_lc_three (b v : 𝔽) (t : ℝ) :
    let K := (6 : ℝ) • selfPairDOne b v t + selfPairP b v t
    let L := selfLBGamma t • K - (2 * t * selfLBGammaT t) • selfPairD b v t
    selfLCAThree b v t = (-3 * Real.sqrt 3) • L := by
  intro K L
  unfold selfLCAThree selfLCNuT L K
  rw [(self_lc_weight t).2]
  module

end HarmonicMap
