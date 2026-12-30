module

public import HarmonicMap.Defs.SelfSCForm
public import HarmonicMap.SixSphere.SelfPairIntegral
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.NormNum.OfScientific

/-!
# The two deductions from the even estimate

III.5C.3 of `main.tex`. Separate the mass and derivative squares.
The cost of the weak interactions consumes twelve units of the first
square, as well as a nonconstant multiple of the residual mass.
-/

open MeasureTheory Set
open scoped RealInnerProductSpace

public section

namespace HarmonicMap

local notation "𝔽" => EuclideanSpace ℝ (Fin 6)
local notation "𝔼" => EuclideanSpace ℝ (Fin 7)
local notation "𝕊" => Metric.sphere (0 : 𝔼) 1
local notation "μ" => sphereMeasure 𝔼


/-- Split the residual weight and the two shifted squares in (SC3). -/
theorem self_sc_split (a : 𝔼) (ha : ‖a‖ = 1) (b m : 𝔽) {F Y D : ℝ → 𝔽}
    (hF : ContinuousOn F (Icc (-1) 1)) (hY : ContinuousOn Y (Icc (-1) 1))
    (hD : ContinuousOn D (Icc (-1) 1)) :
    let ν := (μ).map (fun ξ : 𝕊 => (⟪(ξ : 𝔼), a⟫ : ℝ))
    let s := fun t : ℝ => 1 - t ^ 2
    let P := fun t : ℝ => m + (21 / 8 * (t ^ 2 - 1 / 7)) • b
    let f := fun t => F t - P t
    let U := fun t => Y t + (1 / Real.sqrt 5) • P t
    let T := fun t => D t + (45 * Real.sqrt 5 / 66 * (t * (1 - 0.8 * t ^ 2))) • b
    (∫ t, (4.2 + 10 * s t) * ‖f t‖ ^ 2 ∂ν) =
      (∫ t, (2 + 10 * s t) * ‖f t‖ ^ 2 ∂ν) + 2.2 * (∫ t, ‖f t‖ ^ 2 ∂ν) ∧
    (∫ t, selfSCShift b m t (Y t) (D t) ∂ν) =
      26 * (∫ t, ‖U t‖ ^ 2 ∂ν) + 5.5 * (∫ t, ‖T t‖ ^ 2 ∂ν) := by
  intro ν s P f U T
  have cp : Continuous P := by unfold P; fun_prop
  have cf : ContinuousOn f (Icc (-1) 1) := hF.sub cp.continuousOn
  have cu : ContinuousOn U (Icc (-1) 1) := by unfold U; fun_prop
  have ct : ContinuousOn T (Icc (-1) 1) := by unfold T; fun_prop
  have i₁ : Integrable (fun t => (2 + 10 * s t) * ‖f t‖ ^ 2) ν := by
    apply self_pair_integrable a ha
    unfold s
    fun_prop
  have i₂ : Integrable (fun t => ‖f t‖ ^ 2) ν := self_pair_integrable a ha (cf.norm.pow 2)
  have i₃ : Integrable (fun t => ‖U t‖ ^ 2) ν := self_pair_integrable a ha (cu.norm.pow 2)
  have i₄ : Integrable (fun t => ‖T t‖ ^ 2) ν := self_pair_integrable a ha (ct.norm.pow 2)
  constructor
  · rw [← integral_const_mul, ← integral_add i₁ (i₂.const_mul _)]
    apply integral_congr_ae
    filter_upwards with t
    ring
  · rw [← integral_const_mul, ← integral_const_mul,
      ← integral_add (i₃.const_mul _) (i₄.const_mul _)]
    rfl

end HarmonicMap
