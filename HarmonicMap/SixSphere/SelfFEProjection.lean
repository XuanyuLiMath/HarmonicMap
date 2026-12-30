module

public import HarmonicMap.SixSphere.SelfWRLow
import HarmonicMap.SixSphere.SelfZonalOrtho
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Removing the two low modes of the angular constant

III.5C.1 of `main.tex`. Express the centered quadratic in the positively
oriented zonal basis and subtract its coefficient together with the mean.
-/

open MeasureTheory Set
open scoped RealInnerProductSpace

public section

namespace HarmonicMap

local notation "𝔼" => EuclideanSpace ℝ (Fin 7)
local notation "𝕊" => Metric.sphere (0 : 𝔼) 1
local notation "μ" => sphereMeasure 𝔼

private theorem fe_quadratic (t : ℝ) : selfWRC 0 * selfZonal 2 t = t ^ 2 - 1 / 7 := by
  have hc : selfZonalC 0 ^ 2 = 1 / 7 := by rw [self_zonal_c_sq]; norm_num
  have h₀ := self_zonal_step 0 t
  have h₁ := self_zonal_step 1 t
  have hz : selfZonal 0 t = 1 := by rw [selfZonal]
  norm_num only [selfZonalLower, Nat.reduceAdd, Nat.reduceSub, zero_mul, add_zero,
    hz, mul_one] at h₀ h₁
  rw [selfWRC, Nat.zero_add]
  linear_combination -t * h₀ - selfZonalC 0 * h₁ - hc

/-- The residual has no degree zero or two, and retains every coefficient from four up. -/
theorem self_fe_projection (a : 𝔼) (ha : ‖a‖ = 1) {F : ℝ → ℝ}
    (hF : ContinuousOn F (Icc (-1) 1)) :
    let ν := (μ).map (fun ξ : 𝕊 => (⟪(ξ : 𝔼), a⟫ : ℝ))
    let m := ∫ t, F t ∂ν
    let b := 14 * (∫ t, (t ^ 2 - 1 / 7) * F t ∂ν)
    let f := fun t => F t - (m + 21 / 8 * (t ^ 2 - 1 / 7) * b)
    selfZonalCoeff ν F 2 = Real.sqrt 3 / 4 * b ∧ selfZonalCoeff ν f 0 = 0 ∧
      selfZonalCoeff ν f 2 = 0 ∧ ∀ j, 4 ≤ j → selfZonalCoeff ν f j = selfZonalCoeff ν F j := by
  intro ν m b f
  obtain ⟨h₀, h₂, -, -⟩ := self_wr_low a ha hF
  change selfZonalCoeff ν F 0 = m at h₀
  change selfWRC 0 * selfZonalCoeff ν F 2 = b / 14 at h₂
  have hs : selfWRC 0 ^ 2 = 4 / 147 := by norm_num [selfWRC, mul_pow, self_zonal_c_sq]
  have hc : 21 / 8 * selfWRC 0 = Real.sqrt 3 / 4 := by
    have hp : 0 < selfWRC 0 := mul_pos (self_zonal_c_pos _) (self_zonal_c_pos _)
    apply (sq_eq_sq₀ (by positivity) (by positivity)).mp
    rw [mul_pow, hs, div_pow (Real.sqrt 3), Real.sq_sqrt (by norm_num)]
    norm_num
  have he : selfZonalCoeff ν F 2 = 21 / 8 * selfWRC 0 * b := by
    linear_combination (147 / 4 * selfWRC 0) * h₂ - (147 / 4 * selfZonalCoeff ν F 2) * hs
  let P := fun t => m * selfZonal 0 t + selfZonalCoeff ν F 2 * selfZonal 2 t
  have cp : Continuous P := (continuous_const.mul (self_zonal_continuous 0)).add
    (continuous_const.mul (self_zonal_continuous 2))
  have hf : f = fun t => 1 * F t + (-1) * P t := by
    funext t
    unfold f P
    rw [show selfZonal 0 t = 1 by rw [selfZonal], ← fe_quadratic, he]
    ring
  have h (j : ℕ) : selfZonalCoeff ν f j = selfZonalCoeff ν F j -
      (m * (if 0 = j then 1 else 0) + selfZonalCoeff ν F 2 * (if 2 = j then 1 else 0)) := by
    rw [hf, self_zonal_linear a ha hF cp.continuousOn]
    unfold P
    rw [self_zonal_linear a ha (self_zonal_continuous 0).continuousOn
      (self_zonal_continuous 2).continuousOn, self_zonal_ortho a ha, self_zonal_ortho a ha]
    ring
  refine ⟨he.trans (by rw [hc]), ?_, ?_, fun j hj => ?_⟩
  · simp [h 0, h₀]
  · simp [h 2]
  · simp [h j, show 0 ≠ j by omega, show 2 ≠ j by omega]

end HarmonicMap
