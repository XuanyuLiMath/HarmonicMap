module

public import HarmonicMap.SixSphere.SelfMQConstant
public import HarmonicMap.SixSphere.SelfHRRadialOne
public import HarmonicMap.SixSphere.SelfHRRadialThree
public import HarmonicMap.SixSphere.SelfHRRadialFive
public import HarmonicMap.SixSphere.SelfMGDiagonal
public import HarmonicMap.SixSphere.SelfAngularAffine
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# The constant function in the last radial block

III.7D.1 of `main.tex`. The tail is obtained by subtracting the three
squared moments from one.
-/

open MeasureTheory Metric Set
open scoped RealInnerProductSpace

public section

namespace HarmonicMap

local notation "𝔼" => EuclideanSpace ℝ (Fin 7)
local notation "𝕊" => sphere (0 : 𝔼) 1
local notation "μ" => sphereMeasure 𝔼


/-- The exact residual norm of the unit shift and the two-sided numerical estimates. -/
theorem self_mq_tail (a : 𝔼) (ha : ‖a‖ = 1) :
    let ν := (μ).map (fun ξ : 𝕊 => (⟪(ξ : 𝔼), a⟫ : ℝ))
    let M := 75 * Real.pi / 256
    let T := selfMOTail ν (fun _ => 1)
    T = 1 - 2415 * M ^ 2 / 2048 - selfMPFive ^ 2 ∧ 0.000198 < T ∧ T < 0.000206 := by
  intro ν M T
  have : IsProbabilityMeasure ν := (self_angular_zonal a ha).1
  have h₁ : (∫ z, selfMOOne z ∂ν) = M / Real.sqrt (6 / 7) :=
    (self_hr_radial_one a ha).2
  have h₃ : (∫ z, selfMGThree z ∂ν) = M / (72 * Real.sqrt (32 / 2079)) :=
    (self_hr_radial_three a ha).2.2
  have h₅ : (∫ z, selfMGFive z ∂ν) = selfMPFive := by
    rw [show selfMGFive = _ from funext self_mg_five]
    exact (self_hr_radial_five a ha).2.2
  have e : T = 1 - 2415 * M ^ 2 / 2048 - selfMPFive ^ 2 := by
    simp only [T, selfMOTail, one_pow, mul_one, integral_const, probReal_univ, one_smul,
      h₁, h₃, h₅]
    rw [div_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 6 / 7),
      div_pow M (72 * Real.sqrt (32 / 2079)), mul_pow (72 : ℝ),
      Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 32 / 2079)]
    ring
  rw [e]
  exact ⟨rfl, self_mq_constant.2.2⟩

end HarmonicMap
