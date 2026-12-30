module

public import HarmonicMap.Defs.SelfNH
import HarmonicMap.SixSphere.SelfGapRadius
import HarmonicMap.SixSphere.SelfWRSixEval
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# The seventh radial mode

III.7B.5 of `main.tex`, (7B.4) and (7B.5). Pairing with the monic
seventh mode annihilates the first three powers of squared height.
-/

open MeasureTheory Metric
open scoped RealInnerProductSpace

public section

namespace HarmonicMap

local notation "𝔼" => EuclideanSpace ℝ (Fin 7)
local notation "𝕊" => sphere (0 : 𝔼) 1
local notation "μ" => sphereMeasure 𝔼

private theorem nh_seven_moment (a : 𝔼) (ha : ‖a‖ = 1) (A B C D : ℝ)
    {F : ℝ → ℝ} (hf : ∀ z, F z = Real.sqrt (1 - z ^ 2) *
      (A + B * z ^ 2 + C * (z ^ 2) ^ 2 + D * (z ^ 2) ^ 3)) :
    let ν := (μ).map (fun ξ : 𝕊 => (⟪(ξ : 𝔼), a⟫ : ℝ))
    (∫ z, F z * (Real.sqrt (1 - z ^ 2) *
      ((z ^ 2) ^ 3 - 15 / 17 * (z ^ 2) ^ 2 + 3 / 17 * z ^ 2 - 1 / 221)) ∂ν) =
      D * (2048 / 71454383) := by
  intro ν
  have h := self_wr_six_eval_7 a ha
    (-A / 221)
    ((40 * A - B) / 221)
    (-18 / 17 * A + (40 * B - C) / 221)
    (32 / 17 * A - 18 / 17 * B + (40 * C - D) / 221)
    (-A + 32 / 17 * B - 18 / 17 * C + 40 / 221 * D)
    (-B + 32 / 17 * C - 18 / 17 * D)
    (-C + 32 / 17 * D) (-D)
  refine Eq.trans ?_ (h.trans ?_)
  · refine integral_congr_ae ?_
    filter_upwards [(self_gap_radius a ha).2.2] with z hz
    rw [hf, mul_mul_mul_comm, ← sq, hz]
    ring
  · ring

/-- The fourth unit profile for the odd degrees in the first angular sector. -/
theorem self_nh_seven (a : 𝔼) (ha : ‖a‖ = 1) :
    let ν := (μ).map (fun ξ : 𝕊 => (⟪(ξ : 𝔼), a⟫ : ℝ))
    (∫ z, selfNHSeven z ^ 2 ∂ν) = 1 ∧
      (∫ z, selfMOOne z * selfNHSeven z ∂ν) = 0 ∧
      (∫ z, selfMGThree z * selfNHSeven z ∂ν) = 0 ∧
      (∫ z, selfMGFive z * selfNHSeven z ∂ν) = 0 := by
  intro ν
  let r := fun z : ℝ => Real.sqrt (1 - z ^ 2)
  let P := fun z => r z * ((z ^ 2) ^ 3 - 15 / 17 * (z ^ 2) ^ 2 + 3 / 17 * z ^ 2 - 1 / 221)
  have h₇ := nh_seven_moment a ha (-1 / 221) (3 / 17) (-15 / 17) 1
    (F := P) (by intro z; unfold P r; ring)
  have h₁ := nh_seven_moment a ha 1 0 0 0 (F := r) (by intro z; unfold r; ring)
  have h₃ := nh_seven_moment a ha (-1 / 9) 1 0 0
    (F := fun z => r z * (z ^ 2 - 1 / 9)) (by intro z; unfold r; ring)
  have h₅ := nh_seven_moment a ha (3 / 143) (-6 / 13) 1 0
    (F := fun z => r z * ((z ^ 2) ^ 2 - 6 * z ^ 2 / 13 + 3 / 143))
    (by intro z; unfold r; ring)
  have h : ∀ z, selfNHSeven z = P z / Real.sqrt (2048 / 71454383) := fun _ => rfl
  refine ⟨?_, ?_, ?_, ?_⟩
  · simp only [h, div_pow, integral_div]
    have ht : (∫ z, P z ^ 2 ∂ν) = 1 * (2048 / 71454383) := by
      simp only [sq]
      exact h₇
    rw [ht, Real.sq_sqrt (by norm_num)]
    norm_num
  · simp only [selfMOOne, selfNHSeven, div_mul_div_comm, integral_div]
    unfold r at h₁
    rw [h₁, zero_mul, zero_div]
  · simp only [selfMGThree, selfNHSeven, div_mul_div_comm, integral_div]
    unfold r at h₃
    rw [h₃, zero_mul, zero_div]
  · simp only [selfMGFive, selfNHSeven, div_mul_div_comm, integral_div]
    unfold r at h₅
    rw [h₅, zero_mul, zero_div]

end HarmonicMap
