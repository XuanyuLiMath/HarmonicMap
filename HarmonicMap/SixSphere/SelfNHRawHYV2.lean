module

public import HarmonicMap.SixSphere.SelfMYIntegral
public import HarmonicMap.Defs.SelfNHProfiles
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Raw radial moments of HYV2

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

private theorem nh_hyv2_one (a : 𝔼) (ha : ‖a‖ = 1) :
    let ν := (μ).map (fun ξ : 𝕊 => (⟪(ξ : 𝔼), a⟫ : ℝ))
    let r := fun t : ℝ => Real.sqrt (1 - t ^ 2)
    (∫ t, (r t) * selfNHHYV2 (r t) ∂ν) =
      23827449 / 45875200 * Real.pi := by
  intro ν r
  let c : ℕ → ℝ
    | 1 => 7632 / 35
    | 3 => -1402039 / 2800
    | 5 => 5738757 / 28000
    | 7 => 2337449 / 28000
    | 9 => 561 / 2000
    | _ => 0
  refine self_my_integral a ha (fun r =>
    r * selfNHHYV2 r) 10 c _ ?_ ?_
  · intro x
    norm_num [sum_range_succ, c, selfNHHYV2]
    ring
  · norm_num [sum_range_succ, c, selfWRMoment]
    ring

private theorem nh_hyv2_three (a : 𝔼) (ha : ‖a‖ = 1) :
    let ν := (μ).map (fun ξ : 𝕊 => (⟪(ξ : 𝔼), a⟫ : ℝ))
    let r := fun t : ℝ => Real.sqrt (1 - t ^ 2)
    (∫ t, (r t) * ((1 - (r t) ^ 2) - 1 / 9) * selfNHHYV2 (r t) ∂ν) =
      1306826203 / 4404019200 * Real.pi := by
  intro ν r
  let c : ℕ → ℝ
    | 1 => 6784 / 35
    | 3 => -298417 / 450
    | 5 => 28682261 / 42000
    | 7 => -32949221 / 252000
    | 9 => -6991403 / 84000
    | 11 => -561 / 2000
    | _ => 0
  refine self_my_integral a ha (fun r =>
    r * ((1 - r ^ 2) - 1 / 9) * selfNHHYV2 r) 12 c _ ?_ ?_
  · intro x
    norm_num [sum_range_succ, c, selfNHHYV2]
    ring
  · norm_num [sum_range_succ, c, selfWRMoment]
    ring

private theorem nh_hyv2_five (a : 𝔼) (ha : ‖a‖ = 1) :
    let ν := (μ).map (fun ξ : 𝕊 => (⟪(ξ : 𝔼), a⟫ : ℝ))
    let r := fun t : ℝ => Real.sqrt (1 - t ^ 2)
    (∫ t, (r t) * ((1 - (r t) ^ 2) ^ 2 - 6 / 13 * (1 - (r t) ^ 2) + 3 / 143) *
      selfNHHYV2 (r t) ∂ν) =
      3027023997 / 26240614400 * Real.pi := by
  intro ν r
  let c : ℕ → ℝ
    | 1 => 122112 / 1001
    | 3 => -3081079 / 5005
    | 5 => 110417179 / 100100
    | 7 => -44006377 / 57200
    | 9 => 27911981 / 364000
    | 11 => 30229757 / 364000
    | 13 => 561 / 2000
    | _ => 0
  refine self_my_integral a ha (fun r =>
    r * ((1 - r ^ 2) ^ 2 - 6 / 13 * (1 - r ^ 2) + 3 / 143) *
      selfNHHYV2 r) 14 c _ ?_ ?_
  · intro x
    norm_num [sum_range_succ, c, selfNHHYV2]
    ring
  · norm_num [sum_range_succ, c, selfWRMoment]
    ring

private theorem nh_hyv2_seven (a : 𝔼) (ha : ‖a‖ = 1) :
    let ν := (μ).map (fun ξ : 𝕊 => (⟪(ξ : 𝔼), a⟫ : ℝ))
    let r := fun t : ℝ => Real.sqrt (1 - t ^ 2)
    (∫ t, (r t) * ((1 - (r t) ^ 2) ^ 3 - 15 / 17 * (1 - (r t) ^ 2) ^ 2 +
        3 / 17 * (1 - (r t) ^ 2) - 1 / 221) * selfNHHYV2 (r t) ∂ν) =
      2850260337 / 519087063040 * Real.pi := by
  intro ν r
  let c : ℕ → ℝ
    | 1 => 488448 / 7735
    | 3 => -17514076 / 38675
    | 5 => 474941433 / 386750
    | 7 => -596985973 / 386750
    | 9 => 2527731517 / 3094000
    | 11 => -114279 / 4000
    | 13 => -2320817 / 28000
    | 15 => -561 / 2000
    | _ => 0
  refine self_my_integral a ha (fun r =>
    r * ((1 - r ^ 2) ^ 3 - 15 / 17 * (1 - r ^ 2) ^ 2 +
        3 / 17 * (1 - r ^ 2) - 1 / 221) * selfNHHYV2 r) 16 c _ ?_ ?_
  · intro x
    norm_num [sum_range_succ, c, selfNHHYV2]
    ring
  · norm_num [sum_range_succ, c, selfWRMoment]
    ring

private theorem nh_hyv2_square (a : 𝔼) (ha : ‖a‖ = 1) :
    let ν := (μ).map (fun ξ : 𝕊 => (⟪(ξ : 𝔼), a⟫ : ℝ))
    let r := fun t : ℝ => Real.sqrt (1 - t ^ 2)
    (∫ t, selfNHHYV2 (r t) ^ 2 ∂ν) =
      598369784611 / 2037750000 := by
  intro ν r
  let c : ℕ → ℝ
    | 0 => 58247424 / 1225
    | 2 => -1337545206 / 6125
    | 4 => 533296890461 / 1568000
    | 6 => -6618808264083 / 39200000
    | 8 => -32514654500371 / 784000000
    | 10 => 13303935667833 / 392000000
    | 12 => 5553812222557 / 784000000
    | 14 => 1311308889 / 28000000
    | 16 => 314721 / 4000000
    | _ => 0
  refine self_my_integral a ha (fun r =>
    selfNHHYV2 r ^ 2) 17 c _ ?_ ?_
  · intro x
    norm_num [sum_range_succ, c, selfNHHYV2]
    ring
  · norm_num [sum_range_succ, c, selfWRMoment]

/-- The monic projections and squared mass of HYV2. -/
theorem self_nh_raw_hyv2 (a : 𝔼) (ha : ‖a‖ = 1) :
    let ν := (μ).map (fun ξ : 𝕊 => (⟪(ξ : 𝔼), a⟫ : ℝ))
    selfNHRaw ν selfNHHYV2
      (23827449 / 45875200 * Real.pi)
      (1306826203 / 4404019200 * Real.pi)
      (3027023997 / 26240614400 * Real.pi)
      (2850260337 / 519087063040 * Real.pi)
      (598369784611 / 2037750000) := by
  intro ν
  exact ⟨nh_hyv2_one a ha, nh_hyv2_three a ha, nh_hyv2_five a ha,
    nh_hyv2_seven a ha, nh_hyv2_square a ha⟩

end HarmonicMap
