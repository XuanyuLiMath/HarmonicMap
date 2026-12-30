module

public import HarmonicMap.SixSphere.SelfLKTest
import HarmonicMap.SixSphere.SelfOCHeight
import HarmonicMap.SixSphere.SelfAngularPoles
import HarmonicMap.SixSphere.SelfZonalLow
import HarmonicMap.SixSphere.SelfZonalRow
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Inverse moment estimate for the two low even modes

III.6B of `main.tex`, (EV5). Test the inverse-radius energy against
a linear combination of the first two even zonal modes. The optimizer
is given by the inverse of their radius-weighted moment matrix.
-/

open MeasureTheory Metric Set
open scoped RealInnerProductSpace

public section

namespace HarmonicMap

local notation "𝔼" => EuclideanSpace ℝ (Fin 7)
local notation "𝕊" => sphere (0 : 𝔼) 1
local notation "μ" => sphereMeasure 𝔼

private theorem lk_dual (a : 𝔼) (ha : ‖a‖ = 1) {f : ℝ → ℝ}
    (hf : ContinuousOn f (Icc (-1) 1)) (A B : ℝ) :
    let ν := (μ).map (fun ξ : 𝕊 => (⟪(ξ : 𝔼), a⟫ : ℝ))
    2 * (A * selfZonalCoeff ν f 0 + B * selfZonalCoeff ν f 2) -
      (6 / 7 * A ^ 2 - 2 * Real.sqrt (4 / 147) * A * B + (1 - 31 / 77) * B ^ 2) ≤
      ∫ t, f t ^ 2 / (1 - t ^ 2) ∂ν := by
  intro ν
  let g := fun t => A + B * selfZonal 2 t
  have cg : Continuous g := continuous_const.add (continuous_const.mul (self_zonal_continuous 2))
  have i₁ : Integrable (fun t => A * f t) ν := (self_pair_integrable a ha hf).const_mul A
  have i₂ : Integrable (fun t => B * (selfZonal 2 t * f t)) ν :=
    (self_zonal_integrable a ha hf 2).const_mul B
  have i₃ : Integrable (fun t => (1 - t ^ 2) * g t ^ 2) ν :=
    self_pair_integrable a ha (((continuous_const.sub (continuous_id.pow 2)).mul
      (cg.pow 2)).continuousOn)
  have he : (∫ t, (1 - t ^ 2) * g t ^ 2 ∂ν) =
       6 / 7 * A ^ 2 - 2 * Real.sqrt (4 / 147) * A * B + (1 - 31 / 77) * B ^ 2 := by
    rw [← self_zonal_table.1]
    exact self_lk_test a ha A B
  rw [← he, (self_zonal_low ν f).1, selfZonalCoeff, ← integral_const_mul,
    ← integral_const_mul B, ← integral_add i₁ i₂, ← integral_const_mul,
    ← integral_sub ((i₁.fun_add i₂).const_mul 2) i₃]
  refine integral_mono_ae (((i₁.fun_add i₂).const_mul 2).sub i₃)
    (self_oc_inverse a ha (hf.pow 2)) ?_
  filter_upwards [(self_angular_poles a ha).1] with t ht
  change 2 * (A * f t + B * (selfZonal 2 t * f t)) -
    (1 - t ^ 2) * (A + B * selfZonal 2 t) ^ 2 ≤ f t ^ 2 / (1 - t ^ 2)
  rw [le_div_iff₀ ht]
  linarith only [sq_nonneg (f t - (1 - t ^ 2) * (A + B * selfZonal 2 t))]

/-- The inverse-radius energy controls the two even zonal coefficients in (EV5). -/
theorem self_lk_inverse (a : 𝔼) (ha : ‖a‖ = 1) {f : ℝ → ℝ}
    (hf : ContinuousOn f (Icc (-1) 1)) :
    let ν := (μ).map (fun ξ : 𝕊 => (⟪(ξ : 𝔼), a⟫ : ℝ))
    let m := selfZonalCoeff ν f 0
    let n := selfZonalCoeff ν f 2
    (14 + 22 / 28) * m ^ 2 + 2 * (22 * Real.sqrt 27 / 28) * m * n +
      (22 - 22 / 28) * n ^ 2 ≤ 12 * (∫ t, f t ^ 2 / (1 - t ^ 2) ∂ν) := by
  intro ν m n
  let x := Real.sqrt (4 / 147)
  let A := 207 / 168 * m + 33 / 16 * x * n
  let B := 33 / 16 * x * m + 99 / 56 * n
  have hx : x ^ 2 = 4 / 147 := Real.sq_sqrt (by norm_num)
  have h₁ : 6 / 7 * A - x * B = m := by
    unfold A B
    linear_combination (-33 / 16 * m) * hx
  have h₂ : (1 - 31 / 77) * B - x * A = n := by
    unfold A B
    linear_combination (-33 / 16 * n) * hx
  have hq : 6 / 7 * A ^ 2 - 2 * x * A * B + (1 - 31 / 77) * B ^ 2 = A * m + B * n := by
    linear_combination A * h₁ + B * h₂
  have he : 33 / 16 * x = 22 * Real.sqrt 27 / 28 / 12 := by
    have hp : 0 ≤ x := Real.sqrt_nonneg _
    apply (sq_eq_sq₀ (by positivity) (by positivity)).mp
    simp only [div_pow, mul_pow, hx, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 27)]
    norm_num
  calc
    _ = 12 * (A * m + B * n) := by
      unfold A B
      rw [he]
      ring
    _ ≤ _ := by
      apply mul_le_mul_of_nonneg_left _ (by norm_num)
      refine le_trans (le_of_eq ?_) (lk_dual a ha hf A B)
      change A * m + B * n = 2 * (A * m + B * n) -
        (6 / 7 * A ^ 2 - 2 * x * A * B + (1 - 31 / 77) * B ^ 2)
      rw [hq]
      ring

end HarmonicMap
