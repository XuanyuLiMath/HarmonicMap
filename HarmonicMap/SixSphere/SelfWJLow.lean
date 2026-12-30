module

public import HarmonicMap.SixSphere.SelfWJIntegrable
public import HarmonicMap.Defs.SelfWRDensity
import HarmonicMap.SixSphere.SelfPairIntegral
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.Ring

/-!
# Integrability of the three low weak modes

III.4E.1 of `main.tex`. The poles at the two ends of the open
latitude interval are integrable in the height measure.
-/

open MeasureTheory Set
open scoped RealInnerProductSpace

public section

namespace HarmonicMap

local notation "𝔼" => EuclideanSpace ℝ (Fin 7)
local notation "𝕊" => Metric.sphere (0 : 𝔼) 1
local notation "μ" => sphereMeasure 𝔼

/-- Integrate the three explicit coefficients after the multiplier is removed. -/
theorem self_wj_low (a : 𝔼) (ha : ‖a‖ = 1) (p : ℝ) {A X Y Z : ℝ → ℝ}
    (hA : Continuous A) (hx : ContinuousOn X (Icc (-1) 1))
    (hy : ContinuousOn Y (Icc (-1) 1)) (hz : ContinuousOn Z (Icc (-1) 1)) :
    let ν := (μ).map (fun ξ : 𝕊 => (⟪(ξ : 𝔼), a⟫ : ℝ))
    let s := fun z : ℝ => 1 - z ^ 2
    let r := fun z => Real.sqrt (s z)
    let W := fun z => selfWRPotential z + 5 * (A z + selfWRSigma / s z)
    Integrable (fun z => (W z - 8.62 * p * r z) * X z +
      (22.49 + 53.31 * s z + 9.34 / s z - 14 * r z) * Y z + 82 * Z z) ν := by
  intro ν s r W
  have hV : Continuous selfWRPotential := by unfold selfWRPotential; fun_prop
  have hr : Continuous r := by unfold r s; fun_prop
  have hs : Continuous s := by unfold s; fun_prop
  have h₁ : Continuous (fun z => selfWRPotential z + 5 * A z - 8.62 * p * r z) := by fun_prop
  have h₂ : Continuous (fun z => 22.49 + 53.31 * s z - 14 * r z) := by fun_prop
  have i₁ := self_wj_integrable a ha h₁ hx (5 * selfWRSigma)
  have i₂ := self_wj_integrable a ha h₂ hy 9.34
  have i₃ := (self_pair_integrable a ha hz).const_mul (82 : ℝ)
  refine ((i₁.add i₂).add i₃).congr (Filter.Eventually.of_forall fun z => ?_)
  simp only [Pi.add_apply, W, s]
  ring

end HarmonicMap
