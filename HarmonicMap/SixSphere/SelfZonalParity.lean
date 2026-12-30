module

public import HarmonicMap.SixSphere.SelfZonalBasic
public import HarmonicMap.SixSphere.SelfSignedLaw
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Parity of the two zonal expansions

III.2D.3, `main.tex` lines 11662–11730. Reflection preserves the signed
height measure. The two-step difference combines modes of the same
parity and its lower coefficient vanishes in the first two degrees.
-/

open MeasureTheory Metric Set
open scoped RealInnerProductSpace

public section

namespace HarmonicMap

local notation "𝔼" => EuclideanSpace ℝ (Fin 7)
local notation "𝕊" => sphere (0 : 𝔼) 1
local notation "μ" => sphereMeasure 𝔼

/-- The parity of a zonal polynomial is that of its degree. -/
theorem self_zonal_parity (j : ℕ) (t : ℝ) :
    selfZonal j (-t) = (-1 : ℝ) ^ j * selfZonal j t := by
  induction j using Nat.twoStepInduction with
  | zero => simp [selfZonal]
  | one => simp [selfZonal, neg_div]
  | more j h₀ h₁ =>
    have hs (z : ℝ) : selfZonal (j + 2) z =
        (z * selfZonal (j + 1) z - selfZonalC j * selfZonal j z) / selfZonalC (j + 1) := by
      rw [selfZonal]
    rw [hs, hs, h₀, h₁, pow_add _ j 2, pow_succ _ j]
    ring

private theorem zonal_opposite (a : 𝔼) (ha : ‖a‖ = 1) {f : ℝ → ℝ} (j : ℕ)
    (he : ∀ t ∈ Icc (-1) 1, (-1 : ℝ) ^ j * f (-t) = -f t) :
    let ν := (μ).map (fun ξ : 𝕊 => (⟪(ξ : 𝔼), a⟫ : ℝ))
    selfZonalCoeff ν f j = 0 ∧ selfZonalH (selfZonalCoeff ν f) j = 0 := by
  intro ν
  have hz (i : ℕ) (hi : (-1 : ℝ) ^ i = (-1 : ℝ) ^ j) : selfZonalCoeff ν f i = 0 := by
    let g := fun t : ℝ => (1 - t ^ 2) ^ 2 * (selfZonal i t * f t)
    unfold selfZonalCoeff ν
    rw [self_signed_law a ha, self_signed_density]
    refine mul_eq_zero_of_right _ (CharZero.eq_neg_self_iff.mp ?_)
    calc
      (∫ t in (-1 : ℝ)..1, g t) = ∫ t in (-1 : ℝ)..1, g (-t) := by
        rw [intervalIntegral.integral_comp_neg g, neg_neg]
      _ = ∫ t in (-1 : ℝ)..1, -g t := by
        refine intervalIntegral.integral_congr fun t ht => ?_
        rw [uIcc_of_le (by norm_num : (-1 : ℝ) ≤ 1)] at ht
        unfold g
        rw [neg_sq, self_zonal_parity, hi, mul_comm ((-1 : ℝ) ^ j), mul_assoc, he t ht,
          mul_neg, mul_neg]
      _ = _ := intervalIntegral.integral_neg
  refine ⟨hz j rfl, ?_⟩
  rw [selfZonalH, hz j rfl, mul_zero]
  by_cases h : 2 ≤ j
  · have hp : (-1 : ℝ) ^ (j - 2) = (-1 : ℝ) ^ j := by
      conv_rhs => rw [← Nat.sub_add_cancel h, pow_add]
      norm_num
    rw [hz _ hp, mul_zero, sub_zero]
  · rcases (show j = 0 ∨ j = 1 by omega) with rfl | rfl <;> norm_num [selfZonalD]

/-- An even profile has no odd ordinary or transformed coefficients. -/
theorem self_zonal_even (a : 𝔼) (ha : ‖a‖ = 1) {f : ℝ → ℝ}
    (he : ∀ t ∈ Icc (-1) 1, f (-t) = f t) (j : ℕ) (hj : Odd j) :
    let ν := (μ).map (fun ξ : 𝕊 => (⟪(ξ : 𝔼), a⟫ : ℝ))
    selfZonalCoeff ν f j = 0 ∧ selfZonalH (selfZonalCoeff ν f) j = 0 := by
  apply zonal_opposite a ha
  intro t ht
  rw [hj.neg_one_pow, he t ht, neg_one_mul]

/-- An odd profile has no even ordinary or transformed coefficients. -/
theorem self_zonal_odd (a : 𝔼) (ha : ‖a‖ = 1) {f : ℝ → ℝ}
    (he : ∀ t ∈ Icc (-1) 1, f (-t) = -f t) (j : ℕ) (hj : Even j) :
    let ν := (μ).map (fun ξ : 𝕊 => (⟪(ξ : 𝔼), a⟫ : ℝ))
    selfZonalCoeff ν f j = 0 ∧ selfZonalH (selfZonalCoeff ν f) j = 0 := by
  apply zonal_opposite a ha
  intro t ht
  rw [hj.neg_one_pow, one_mul, he t ht]

end HarmonicMap
