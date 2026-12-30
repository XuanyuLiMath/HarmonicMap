module

public import HarmonicMap.Defs.SelfWRMoment
public import HarmonicMap.SixSphere.SelfWRRadius
import HarmonicMap.SixSphere.SelfEvenRadius
import HarmonicMap.SixSphere.SelfAngularAffine
import HarmonicMap.SixSphere.SelfPairIntegral
import Mathlib.Tactic.Ring

/-!
# Integrating polynomials in the radius

III.4A.3, `main.tex` lines 13826–13837. Evaluate each monomial
from the two initial moments. A factor of squared height on the
left introduces the denominator in (WR).
-/

open MeasureTheory Set
open scoped RealInnerProductSpace

public section

namespace HarmonicMap

local notation "𝔼" => EuclideanSpace ℝ (Fin 7)
local notation "𝕊" => Metric.sphere (0 : 𝔼) 1
local notation "μ" => sphereMeasure 𝔼

/-- The two moment formulas with initial values inserted. -/
theorem self_wr_moment (a : 𝔼) (ha : ‖a‖ = 1) (j : ℕ) :
    let ν := (μ).map (fun ξ : 𝕊 => (⟪(ξ : 𝔼), a⟫ : ℝ))
    let r := fun t : ℝ => Real.sqrt (1 - t ^ 2)
    let M := 75 * Real.pi / 256
    (∫ t, r t ^ j ∂ν) = selfWRMoment M j ∧
      (∫ t, t ^ 2 * r t ^ j ∂ν) = selfWRMoment M j / (7 + (j : ℝ)) := by
  intro ν r M
  have hi (k : ℕ) : (∫ t, r t ^ k ∂ν) = selfWRMoment M k := by
    induction k using Nat.twoStepInduction with
    | zero =>
      have : IsProbabilityMeasure ν := (self_angular_zonal a ha).1
      simp [selfWRMoment]
    | one =>
      simp only [selfWRMoment, pow_one]
      exact (self_even_radius a ha).2.2.1
    | more k ih _ =>
      rw [selfWRMoment, ← ih]
      exact (self_wr_radius a ha k).2
  exact ⟨hi _, (self_wr_radius a ha j).1.trans (congrArg (· / (7 + (j : ℝ))) (hi j))⟩

/-- Evaluate a radius polynomial with or without the extra squared height. -/
theorem self_wr_polynomial_integral (a : 𝔼) (ha : ‖a‖ = 1) (n : ℕ) (c : ℕ → ℝ) :
    let ν := (μ).map (fun ξ : 𝕊 => (⟪(ξ : 𝔼), a⟫ : ℝ))
    let r := fun t : ℝ => Real.sqrt (1 - t ^ 2)
    let M := 75 * Real.pi / 256
    let P := fun x : ℝ => ∑ j ∈ Finset.range n, c j * x ^ j
    (∫ t, P (r t) ∂ν) = (∑ j ∈ Finset.range n, c j * selfWRMoment M j) ∧
      (∫ t, t ^ 2 * P (r t) ∂ν) =
        ∑ j ∈ Finset.range n, c j * (selfWRMoment M j / (7 + (j : ℝ))) := by
  intro ν r M P
  have cr : Continuous r := (continuous_const.sub (continuous_id.pow 2)).sqrt
  have hi (j : ℕ) : Integrable (fun t => c j * r t ^ j) ν :=
    self_pair_integrable a ha (continuous_const.mul (cr.pow j)).continuousOn
  have hj (j : ℕ) : Integrable (fun t : ℝ => t ^ 2 * (c j * r t ^ j)) ν :=
    self_pair_integrable a ha
      ((continuous_id.pow 2).mul (continuous_const.mul (cr.pow j))).continuousOn
  unfold P
  constructor
  · rw [integral_finsetSum _ fun j _ => hi j]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [integral_const_mul]
    exact congrArg (c j * ·) (self_wr_moment a ha j).1
  · simp_rw [Finset.mul_sum]
    rw [integral_finsetSum _ fun j _ => hj j]
    refine Finset.sum_congr rfl fun j _ => ?_
    simp_rw [mul_left_comm _ (c j)]
    rw [integral_const_mul]
    exact congrArg (c j * ·) (self_wr_moment a ha j).2

end HarmonicMap
