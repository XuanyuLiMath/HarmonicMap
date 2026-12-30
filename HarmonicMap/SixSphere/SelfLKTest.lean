module

public import HarmonicMap.SixSphere.SelfZonalOrtho
public import HarmonicMap.SixSphere.SelfZonalParseval
public import HarmonicMap.SixSphere.SelfZonalRow
public import HarmonicMap.SixSphere.SelfWRLow
public import HarmonicMap.SixSphere.SelfPairIntegral
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

/-!
# Two low zonal modes with the weight s

III.6B.2 of `main.tex`. The three-term recurrence gives the exact
Gram matrix for testing the singular term against 1 and Q.
-/

open MeasureTheory Metric Set
open scoped RealInnerProductSpace

public section

namespace HarmonicMap

local notation "𝔼" => EuclideanSpace ℝ (Fin 7)
local notation "𝕊" => sphere (0 : 𝔼) 1
local notation "μ" => sphereMeasure 𝔼

private theorem lk_sum_sq (a : 𝔼) (ha : ‖a‖ = 1) (i j : ℕ) (hij : i ≠ j) (A B : ℝ) :
    let ν := (μ).map (fun ξ : 𝕊 => (⟪(ξ : 𝔼), a⟫ : ℝ))
    (∫ t, (A * selfZonal i t + B * selfZonal j t) ^ 2 ∂ν) = A ^ 2 + B ^ 2 := by
  intro ν
  let g := fun t => A * selfZonal i t + B * selfZonal j t
  have cg : ContinuousOn g (Icc (-1) 1) :=
    (continuousOn_const.mul (self_zonal_continuous i).continuousOn).add
      (continuousOn_const.mul (self_zonal_continuous j).continuousOn)
  have eq (t : ℝ) : g t ^ 2 = A * (selfZonal i t * g t) + B * (selfZonal j t * g t) := by
    rw [sq, ← mul_assoc, ← mul_assoc B, ← add_mul]
  change (∫ t, g t ^ 2 ∂ν) = _
  simp_rw [eq]
  rw [integral_add ((self_zonal_integrable a ha cg i).const_mul A)
    ((self_zonal_integrable a ha cg j).const_mul B), integral_const_mul, integral_const_mul]
  change A * selfZonalCoeff ν g i + B * selfZonalCoeff ν g j = _
  have e := self_zonal_linear a ha (self_zonal_continuous i).continuousOn
    (self_zonal_continuous j).continuousOn A B
  unfold g ν
  simp [e, self_zonal_ortho a ha, hij, Ne.symm hij]
  ring

/-- The mixed coefficient of the constant and the normalized quadratic. -/
theorem self_lk_c : selfWRC 0 = Real.sqrt (4 / 147) := by
  have hc : 0 < selfWRC 0 := mul_pos (self_zonal_c_pos _) (self_zonal_c_pos _)
  apply (sq_eq_sq₀ hc.le (Real.sqrt_nonneg _)).mp
  rw [Real.sq_sqrt (by norm_num)]
  norm_num [selfWRC, mul_pow, self_zonal_c_sq]

/-- The Gram matrix of the two low modes with the squared radius as weight. -/
theorem self_lk_test (a : 𝔼) (ha : ‖a‖ = 1) (A B : ℝ) :
    let ν := (μ).map (fun ξ : 𝕊 => (⟪(ξ : 𝔼), a⟫ : ℝ))
    (∫ t, (1 - t ^ 2) * (A + B * selfZonal 2 t) ^ 2 ∂ν) =
      6 / 7 * A ^ 2 - 2 * Real.sqrt (4 / 147) * A * B + (1 - selfZonalM 2) * B ^ 2 := by
  intro ν
  have hc : ContinuousOn (fun t => A + B * selfZonal 2 t) (Icc (-1) 1) :=
    continuousOn_const.add (continuousOn_const.mul (self_zonal_continuous 2).continuousOn)
  have hr := lk_sum_sq a ha 0 2 (by decide) A B
  have h₀ (t : ℝ) : selfZonal 0 t = 1 := by rw [selfZonal]
  simp only [h₀, mul_one] at hr
  have ht (t : ℝ) : t * (A + B * selfZonal 2 t) =
      (A * selfZonalC 0 + B * selfZonalC 1) * selfZonal 1 t +
      B * selfZonalC 2 * selfZonal 3 t := by
    have h := self_zonal_step 0 t
    simp only [h₀, selfZonalLower, mul_one, add_zero] at h
    rw [mul_add, mul_left_comm t B, self_zonal_step 2 t, mul_comm t A, congrArg (A * ·) h]
    norm_num only [selfZonalLower, Nat.reduceSub, Nat.reduceAdd]
    ring
  have hC : selfZonalC 0 ^ 2 = 1 / 7 := by rw [self_zonal_c_sq]; norm_num
  rw [← self_zonal_difference a ha hc, hr]
  simp_rw [ht]
  rw [lk_sum_sq a ha 1 3 (by decide), ← self_lk_c]
  simp only [selfZonalM, selfZonalLower, selfWRC, Nat.zero_add, add_sq, mul_pow, hC]
  ring

end HarmonicMap
