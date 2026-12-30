module

public import HarmonicMap.SixSphere.SelfHRMoments
import HarmonicMap.SixSphere.SelfAngularReflect
import Mathlib.MeasureTheory.Group.MeasurableEquiv
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# The normalized fifth radial factor

III.3B.3 of `main.tex`, (DE5). Reflection kills the odd height
moments. The two even moments eliminate the remaining lower
degrees in the first angular mode.
-/

open MeasureTheory Metric
open scoped RealInnerProductSpace

public section

namespace HarmonicMap

local notation "𝔼" => EuclideanSpace ℝ (Fin 7)
local notation "𝕊" => sphere (0 : 𝔼) 1
local notation "μ" => sphereMeasure 𝔼

/-- Lower moment conditions, unit norm and mean for the fifth radial factor in (DE5). -/
theorem self_hr_radial_five (a : 𝔼) (ha : ‖a‖ = 1) :
    let ν := (μ).map (fun ξ : 𝕊 => (⟪(ξ : 𝔼), a⟫ : ℝ))
    let r := fun z : ℝ => Real.sqrt (1 - z ^ 2)
    let d := Real.sqrt (32 / 2079 * (216 / 5577))
    let f := fun z => r z * (z ^ 4 - 6 / 13 * z ^ 2 + 3 / 143) / d
    (∀ n : ℕ, n < 4 → (∫ z, f z * (z ^ n * r z) ∂ν) = 0) ∧
      (∫ z, f z ^ 2 ∂ν) = 1 ∧
      (∫ z, f z ∂ν) = 9 * (75 * Real.pi / 256) / (11440 * d) := by
  intro ν r d f
  let s := fun z : ℝ => 1 - z ^ 2
  let q := fun z : ℝ => z ^ 4 - 6 / 13 * z ^ 2 + 3 / 143
  have hr : ∀ᵐ z ∂ν, r z ^ 2 = s z := (self_gap_radius a ha).2.2
  obtain ⟨h₀, h₂, hs, hm⟩ := self_hr_moments a ha
  refine ⟨?_, ?_, ?_⟩
  · intro n hn
    have he : (∫ z, f z * (z ^ n * r z) ∂ν) = (∫ z, s z * z ^ n * q z ∂ν) / d := by
      rw [← integral_div]
      apply integral_congr_ae
      filter_upwards [hr] with z hz
      change r z * q z / d * (z ^ n * r z) = s z * z ^ n * q z / d
      rw [← hz]
      ring
    rw [he]
    suffices h : (∫ z, s z * z ^ n * q z ∂ν) = 0 by rw [h, zero_div]
    rcases (show n = 0 ∨ n = 2 ∨ Odd n by
      rw [Nat.odd_iff]
      omega) with rfl | rfl | ho
    · simp only [pow_zero, mul_one]
      exact h₀
    · exact h₂
    · let g := fun z => s z * z ^ n * q z
      have hg (z : ℝ) : g (-z) = -g z := by
        simp only [g, s, q, neg_sq, show (-z) ^ 4 = z ^ 4 by ring, ho.neg_pow, mul_neg, neg_mul]
      have h : (∫ z, g (-z) ∂ν) = ∫ z, g z ∂ν :=
        (self_angular_reflect a).integral_comp (MeasurableEquiv.neg ℝ).measurableEmbedding g
      simp_rw [hg] at h
      rw [integral_neg] at h
      exact CharZero.eq_neg_self_iff.mp h.symm
  · have hd : d ^ 2 = 32 / 2079 * (216 / 5577) := Real.sq_sqrt (by norm_num)
    calc
      _ = ∫ z, s z * q z ^ 2 / d ^ 2 ∂ν := by
        apply integral_congr_ae
        filter_upwards [hr] with z hz
        change (r z * q z / d) ^ 2 = s z * q z ^ 2 / d ^ 2
        rw [div_pow, mul_pow, hz]
      _ = 1 := by
        change (∫ z, (1 - z ^ 2) * (z ^ 4 - 6 / 13 * z ^ 2 + 3 / 143) ^ 2 / d ^ 2 ∂ν) = 1
        rw [integral_div, hs, hd]
        norm_num
  · unfold f
    rw [integral_div, hm, div_div]

end HarmonicMap
