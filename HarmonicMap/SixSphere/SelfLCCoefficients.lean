module

public import HarmonicMap.SixSphere.SelfLCWeight
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Module
import Mathlib.Tactic.Positivity

/-!
# Converting the symmetric coefficients from (EC5) to (EV9)

III.6A.1 and III.6A.5 of `main.tex`. Separate the three additions coming from
the interaction with the polynomial mean.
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

/-- Stated once for its uses here and in `SelfLDRows`. -/
theorem self_lc_inverse : (Real.sqrt 3)⁻¹ = Real.sqrt 3 / 3 := by
  have h : Real.sqrt 3 ≠ 0 := by positivity
  rw [← one_div, div_eq_div_iff h (by norm_num), Real.mul_self_sqrt (by norm_num), one_mul]

/-- The three vector additions to the fixed input from the polynomial mean. -/
theorem self_lc_coefficients (b v : 𝔽) (t : ℝ) :
    let r := Real.sqrt (1 - t ^ 2)
    let U := selfLAU b v t
    let M := selfLAM b v t
    let H := selfLAH b v t
    let c := selfLBGamma t
    let K := (6 : ℝ) • selfPairDOne b v t + selfPairP b v t
    let L := c • K - (2 * t * selfLBGammaT t) • selfPairD b v t
    let P := selfLCMean b v t
    selfLCRaise b v t = selfLBCoeffA U M H c L + (216 * r) • P ∧
      selfLCTangent b v t = selfLBCoeffB U M H c L - (432 * r) • P ∧
      selfLCLower b v t = (Real.sqrt 120)⁻¹ • (selfLBCoeffD U M H c L + (648 * r) • P) := by
  intro r U M H c K L P
  have ha : selfLCAThree b v t = (-3 * Real.sqrt 3) • L := self_lc_three b v t
  have hv : selfLCV t = -3 * Real.sqrt 3 * c := (self_lc_weight t).2
  refine ⟨?_, ?_, ?_⟩
  · change U - H + (selfLCV t / 45) • (U + (20 : ℝ) • M) +
      (1 / 5 : ℝ) • selfLCAThree b v t + (216 * r) • P = _
    rw [ha, hv, selfLBCoeffA, _root_.mul_inv_rev, self_lc_inverse]
    module
  · change U - (3 : ℝ) • M + (2 : ℝ) • H -
      (selfLCV t / 9) • (U + (5 : ℝ) • M) - (2 / 3 : ℝ) • selfLCAThree b v t -
      (432 * r) • P = _
    rw [ha, hv, selfLBCoeffB, self_lc_inverse]
    module
  · change (Real.sqrt 120)⁻¹ • ((1 + selfLCV t) • U + (12 : ℝ) • M +
      (7 : ℝ) • H + selfLCAThree b v t + (648 * r) • P) = _
    rw [ha, hv, selfLBCoeffD]
    module

end HarmonicMap
