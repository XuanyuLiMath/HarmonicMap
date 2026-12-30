module

public import HarmonicMap.SixSphere.SelfMYIntegral
public import HarmonicMap.Defs.SelfNHProfiles
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Raw radial moments of RVV

III.7B.5 of `main.tex`. Use the four monic coordinates
and integrate the full square before the projection.
-/

open MeasureTheory Metric Finset
open scoped RealInnerProductSpace

public section

namespace HarmonicMap

local notation "𝔼" => EuclideanSpace ℝ (Fin 7)
local notation "𝔽" => EuclideanSpace ℝ (Fin 6)
local notation "𝕊" => sphere (0 : 𝔼) 1
local notation "μ" => sphereMeasure 𝔼

private theorem nh_rvv_one (a : 𝔼) (ha : ‖a‖ = 1) :
    let ν := (μ).map (fun ξ : 𝕊 => (⟪(ξ : 𝔼), a⟫ : ℝ))
    let r := fun t : ℝ => Real.sqrt (1 - t ^ 2)
    (∫ t, (r t) * selfNHRVV (r t) ∂ν) =
      -180209847 / 6553600 * Real.pi := by
  intro ν r
  let c : ℕ → ℝ
    | 1 => 792 / 5
    | 3 => -170173 / 800
    | 5 => -334883 / 4000
    | 7 => -561 / 2000
    | _ => 0
  refine self_my_integral a ha (fun r =>
    r * selfNHRVV r) 8 c _ ?_ ?_
  · intro x
    norm_num [sum_range_succ, c, selfNHRVV]
    ring
  · norm_num [sum_range_succ, c, selfWRMoment]
    ring

private theorem nh_rvv_three (a : 𝔼) (ha : ‖a‖ = 1) :
    let ν := (μ).map (fun ξ : 𝕊 => (⟪(ξ : 𝔼), a⟫ : ℝ))
    let r := fun t : ℝ => Real.sqrt (1 - t ^ 2)
    (∫ t, (r t) * ((1 - (r t) ^ 2) - 1 / 9) * selfNHRVV (r t) ∂ν) =
      35179207 / 19660800 * Real.pi := by
  intro ν r
  let c : ℕ → ℝ
    | 1 => 704 / 5
    | 3 => -312733 / 900
    | 5 => 4978721 / 36000
    | 7 => 1001657 / 12000
    | 9 => 561 / 2000
    | _ => 0
  refine self_my_integral a ha (fun r =>
    r * ((1 - r ^ 2) - 1 / 9) * selfNHRVV r) 10 c _ ?_ ?_
  · intro x
    norm_num [sum_range_succ, c, selfNHRVV]
    ring
  · norm_num [sum_range_succ, c, selfWRMoment]
    ring

private theorem nh_rvv_five (a : 𝔼) (ha : ‖a‖ = 1) :
    let ν := (μ).map (fun ξ : 𝕊 => (⟪(ξ : 𝔼), a⟫ : ℝ))
    let r := fun t : ℝ => Real.sqrt (1 - t ^ 2)
    (∫ t, (r t) * ((1 - (r t) ^ 2) ^ 2 - 6 / 13 * (1 - (r t) ^ 2) + 3 / 143) *
      selfNHRVV (r t) ∂ν) =
      1161248001 / 29989273600 * Real.pi := by
  intro ν r
  let c : ℕ → ℝ
    | 1 => 1152 / 13
    | 3 => -518653 / 1430
    | 5 => 12550223 / 28600
    | 7 => -874349 / 10400
    | 9 => -4331039 / 52000
    | 11 => -561 / 2000
    | _ => 0
  refine self_my_integral a ha (fun r =>
    r * ((1 - r ^ 2) ^ 2 - 6 / 13 * (1 - r ^ 2) + 3 / 143) *
      selfNHRVV r) 12 c _ ?_ ?_
  · intro x
    norm_num [sum_range_succ, c, selfNHRVV]
    ring
  · norm_num [sum_range_succ, c, selfWRMoment]
    ring

private theorem nh_rvv_seven (a : 𝔼) (ha : ‖a‖ = 1) :
    let ν := (μ).map (fun ξ : 𝕊 => (⟪(ξ : 𝔼), a⟫ : ℝ))
    let r := fun t : ℝ => Real.sqrt (1 - t ^ 2)
    (∫ t, (r t) * ((1 - (r t) ^ 2) ^ 3 - 15 / 17 * (1 - (r t) ^ 2) ^ 2 +
        3 / 17 * (1 - (r t) ^ 2) - 1 / 221) * selfNHRVV (r t) ∂ν) =
      84005061 / 23173529600 * Real.pi := by
  intro ν r
  let c : ℕ → ℝ
    | 1 => 50688 / 1105
    | 3 => -92698 / 325
    | 5 => 67570271 / 110500
    | 7 => -108454683 / 221000
    | 9 => 28657 / 800
    | 11 => 332507 / 4000
    | 13 => 561 / 2000
    | _ => 0
  refine self_my_integral a ha (fun r =>
    r * ((1 - r ^ 2) ^ 3 - 15 / 17 * (1 - r ^ 2) ^ 2 +
        3 / 17 * (1 - r ^ 2) - 1 / 221) * selfNHRVV r) 14 c _ ?_ ?_
  · intro x
    norm_num [sum_range_succ, c, selfNHRVV]
    ring
  · norm_num [sum_range_succ, c, selfWRMoment]
    ring

private theorem nh_rvv_square (a : 𝔼) (ha : ‖a‖ = 1) :
    let ν := (μ).map (fun ξ : 𝕊 => (⟪(ξ : 𝔼), a⟫ : ℝ))
    let r := fun t : ℝ => Real.sqrt (1 - t ^ 2)
    (∫ t, selfNHRVV (r t) ^ 2 ∂ν) =
      32403444447763 / 3003000000 := by
  intro ν r
  let c : ℕ → ℝ
    | 0 => 627264 / 25
    | 2 => -16847127 / 250
    | 4 => 479372017 / 25600
    | 6 => 56845864919 / 1600000
    | 8 => 114055964749 / 16000000
    | 10 => 187869363 / 4000000
    | 12 => 314721 / 4000000
    | _ => 0
  refine self_my_integral a ha (fun r =>
    selfNHRVV r ^ 2) 13 c _ ?_ ?_
  · intro x
    norm_num [sum_range_succ, c, selfNHRVV]
    ring
  · norm_num [sum_range_succ, c, selfWRMoment]

/-- The monic projections and squared mass of RVV. -/
theorem self_nh_raw_rvv (a : 𝔼) (ha : ‖a‖ = 1) :
    let ν := (μ).map (fun ξ : 𝕊 => (⟪(ξ : 𝔼), a⟫ : ℝ))
    selfNHRaw ν selfNHRVV
      (-180209847 / 6553600 * Real.pi)
      (35179207 / 19660800 * Real.pi)
      (1161248001 / 29989273600 * Real.pi)
      (84005061 / 23173529600 * Real.pi)
      (32403444447763 / 3003000000) := by
  intro ν
  exact ⟨nh_rvv_one a ha, nh_rvv_three a ha, nh_rvv_five a ha,
    nh_rvv_seven a ha, nh_rvv_square a ha⟩

end HarmonicMap
