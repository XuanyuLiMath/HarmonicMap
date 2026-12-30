module

public import HarmonicMap.SixSphere.SelfLKTest
public import HarmonicMap.SixSphere.SelfLEProj
public import HarmonicMap.Defs.SelfLK
public import HarmonicMap.SixSphere.SelfAngularPoles
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum

/-!
# The projection of rQ

III.6B.2 of `main.tex`. The projection onto 1 and x has the same
normalization as the first two even zonal coefficients.
-/

open MeasureTheory Metric Set
open scoped RealInnerProductSpace

public section

namespace HarmonicMap

local notation "𝔼" => EuclideanSpace ℝ (Fin 7)
local notation "𝕊" => sphere (0 : 𝔼) 1
local notation "μ" => sphereMeasure 𝔼

private theorem lk_quadratic (t : ℝ) : selfWRC 0 * selfZonal 2 t = t ^ 2 - 1 / 7 := by
  have hc : selfZonalC 0 ^ 2 = 1 / 7 := by rw [self_zonal_c_sq]; norm_num
  have h₀ := self_zonal_step 0 t
  have h₁ := self_zonal_step 1 t
  have hz : selfZonal 0 t = 1 := by rw [selfZonal]
  norm_num only [selfZonalLower, Nat.reduceAdd, Nat.reduceSub, zero_mul, add_zero,
    hz, mul_one] at h₀ h₁
  rw [selfWRC, Nat.zero_add]
  linear_combination -t * h₀ - selfZonalC 0 * h₁ - hc

/-- The projection onto the first two even zonal modes. -/
theorem self_lk_proj (a : 𝔼) (ha : ‖a‖ = 1) {f : ℝ → ℝ}
    (hf : ContinuousOn f (Icc (-1) 1)) (t : ℝ) :
    let ν := (μ).map (fun ξ : 𝕊 => (⟪(ξ : 𝔼), a⟫ : ℝ))
    selfLEProj ν f t = selfZonalCoeff ν f 0 + selfZonalCoeff ν f 2 * selfZonal 2 t := by
  intro ν
  obtain ⟨h₀, h₂, -⟩ := self_wr_low a ha hf
  have hc : selfWRC 0 ^ 2 = 4 / 147 := by rw [self_lk_c, Real.sq_sqrt (by norm_num)]
  have hm : (∫ z, (z ^ 2 - 1 / 7) * f z ∂ν) = selfWRC 0 * selfZonalCoeff ν f 2 := by
    unfold ν
    rw [h₂]
    ring
  rw [selfLEProj, h₀, hm, ← lk_quadratic]
  linear_combination (147 / 4 * selfZonalCoeff ν f 2 * selfZonal 2 t) * hc

/-- Removing the two low modes subtracts their two squared coefficients. -/
theorem self_lk_mass (a : 𝔼) (ha : ‖a‖ = 1) {f : ℝ → ℝ}
    (hf : ContinuousOn f (Icc (-1) 1)) :
    let ν := (μ).map (fun ξ : 𝕊 => (⟪(ξ : 𝔼), a⟫ : ℝ))
    (∫ t, f t ^ 2 ∂ν) = selfZonalCoeff ν f 0 ^ 2 + selfZonalCoeff ν f 2 ^ 2 +
      ∫ t, (f t - selfLEProj ν f t) ^ 2 ∂ν := by
  intro ν
  have hp : (fun t => selfLEProj ν f t) = fun t =>
      (∫ z, f z ∂ν) + 21 / 8 * (t ^ 2 - 1 / 7) * (14 * ∫ z, (z ^ 2 - 1 / 7) * f z ∂ν) := by
    funext t
    unfold selfLEProj
    ring
  have h := (self_wr_low a ha hf).2.2.2
  have e := congrFun hp
  simp_rw [e]
  rw [h, add_sub_cancel]

/-- Both low coefficients and the exact squared residual for the test rQ. -/
theorem self_lk_rq (a : 𝔼) (ha : ‖a‖ = 1) :
    let ν := (μ).map (fun ξ : 𝕊 => (⟪(ξ : 𝔼), a⟫ : ℝ))
    let g := fun t : ℝ => Real.sqrt (1 - t ^ 2) * selfZonal 2 t
    selfZonalCoeff ν g 0 = selfLKZero ν ∧ selfZonalCoeff ν g 2 = selfLKTwo ν ∧
      (∫ t, (g t - selfLEProj ν g t) ^ 2 ∂ν) = selfLKRest ν := by
  intro ν g
  have h₀ : selfZonalCoeff ν g 0 = selfLKZero ν := (self_zonal_low ν g).1
  have h₂ : selfZonalCoeff ν g 2 = selfLKTwo ν := by
    refine integral_congr_ae (ae_of_all _ fun t => ?_)
    unfold g
    ring
  refine ⟨h₀, h₂, ?_⟩
  have cg : ContinuousOn g (Icc (-1) 1) :=
    (continuous_const.sub (continuous_id.pow 2)).sqrt.continuousOn.mul
      (self_zonal_continuous 2).continuousOn
  have h : (∫ t, g t ^ 2 ∂ν) = 1 - selfZonalM 2 := by
    have h' := self_lk_test a ha 0 1
    norm_num at h'
    refine Eq.trans (integral_congr_ae ?_) h'
    filter_upwards [(self_angular_poles a ha).1] with t ht
    unfold g
    rw [mul_pow, Real.sq_sqrt ht.le]
  rw [self_lk_mass a ha cg, h₀, h₂] at h
  unfold selfLKRest
  linarith only [h]

end HarmonicMap
