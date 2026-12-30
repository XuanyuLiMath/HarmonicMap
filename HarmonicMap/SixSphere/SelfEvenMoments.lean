module

public import HarmonicMap.SixSphere.SelfSignedLaw
import HarmonicMap.SixSphere.SelfAngularPoles
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-!
# Even height moments with a reciprocal radius weight

III.2D.2, `main.tex` lines 11619–11660. The density cancels the denominator
of the weighted moment. Consecutive weighted moments differ by the ordinary
moment because the two poles have measure zero.
-/

open MeasureTheory Metric
open scoped RealInnerProductSpace

public section

namespace HarmonicMap

local notation "𝔼" => EuclideanSpace ℝ (Fin 7)
local notation "𝕊" => sphere (0 : 𝔼) 1
local notation "μ" => sphereMeasure 𝔼

/-- Ordinary and reciprocal-weighted even moments of signed height. -/
theorem self_even_moments (a : 𝔼) (ha : ‖a‖ = 1) (k : ℕ) :
    let ν := (μ).map (fun ξ : 𝕊 => (⟪(ξ : 𝔼), a⟫ : ℝ))
    let x := fun t : ℝ => t ^ 2
    let s := fun t => 1 - x t
    Integrable (fun t => x t ^ k / s t) ν ∧
      (∫ t, x t ^ k ∂ν) = 15 / ((2 * (k : ℝ) + 1) * (2 * k + 3) * (2 * k + 5)) ∧
      (∫ t, x t ^ k / s t ∂ν) = 15 / (4 * (2 * (k : ℝ) + 1) * (2 * k + 3)) := by
  intro ν x s
  have hi (m : ℕ) : IntervalIntegrable (fun t : ℝ => (t ^ 2) ^ m) volume (-1) 1 :=
    ((continuous_id.pow 2).pow m).intervalIntegrable _ _
  have hj (m : ℕ) : (∫ t in (-1 : ℝ)..1, (t ^ 2) ^ m) = 2 / (2 * (m : ℝ) + 1) := by
    simp_rw [← pow_mul]
    rw [integral_pow, pow_succ (-1 : ℝ), pow_mul]
    norm_num
  have hw (m : ℕ) : (∫ t, x t ^ m / s t ∂ν) =
      15 / (4 * (2 * (m : ℝ) + 1) * (2 * m + 3)) := by
    have he (t : ℝ) : (1 - t ^ 2) ^ 2 * ((t ^ 2) ^ m / (1 - t ^ 2)) =
        (t ^ 2) ^ m - (t ^ 2) ^ (m + 1) := by
      rw [pow_succ _ m, ← mul_one_sub]
      by_cases ht : 1 - t ^ 2 = 0
      · simp [ht]
      field_simp
    unfold ν s x
    rw [self_signed_law a ha, self_signed_density]
    simp_rw [he]
    rw [intervalIntegral.integral_sub (hi m) (hi (m + 1)), hj, hj]
    push_cast
    rw [show 2 * ((m : ℝ) + 1) + 1 = 2 * m + 3 by ring]
    field_simp
    ring
  have hint (m : ℕ) : Integrable (fun t => x t ^ m / s t) ν :=
    Integrable.of_integral_ne_zero (by rw [hw]; positivity)
  refine ⟨hint k, ?_, hw k⟩
  have he : (fun t => x t ^ k) =ᵐ[ν] fun t => x t ^ k / s t - x t ^ (k + 1) / s t := by
    filter_upwards [(self_angular_poles a ha).1] with t ht
    have hs : s t ≠ 0 := ht.ne'
    rw [← sub_div, pow_succ, ← mul_one_sub, mul_div_cancel_right₀ _ hs]
  rw [integral_congr_ae he, integral_sub (hint k) (hint (k + 1)), hw, hw]
  push_cast
  rw [show 2 * ((k : ℝ) + 1) + 1 = 2 * k + 3 by ring,
    show 2 * ((k : ℝ) + 1) + 3 = 2 * k + 5 by ring]
  field_simp
  ring

end HarmonicMap
