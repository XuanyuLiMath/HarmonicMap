module

public import HarmonicMap.SixSphere.SelfMYIntegral
public import HarmonicMap.Defs.SelfNHProfiles
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Raw radial moments of NNV2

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

private theorem nh_nnv2_one (a : 𝔼) (ha : ‖a‖ = 1) :
    let ν := (μ).map (fun ξ : 𝕊 => (⟪(ξ : 𝔼), a⟫ : ℝ))
    let r := fun t : ℝ => Real.sqrt (1 - t ^ 2)
    (∫ t, (r t) * selfNHNNV2 (r t) ∂ν) =
      -4335 / 616 + 79123449 / 45875200 * Real.pi := by
  intro ν r
  let c : ℕ → ℝ
    | 1 => 3072 / 35
    | 2 => 28611 / 112
    | 3 => -528439 / 2800
    | 4 => -71961 / 224
    | 5 => 810757 / 28000
    | 6 => 867 / 32
    | 7 => 2337449 / 28000
    | 9 => 561 / 2000
    | _ => 0
  refine self_my_integral a ha (fun r =>
    r * selfNHNNV2 r) 10 c _ ?_ ?_
  · intro x
    norm_num [sum_range_succ, c, selfNHNNV2]
    ring
  · norm_num [sum_range_succ, c, selfWRMoment]
    ring

private theorem nh_nnv2_three (a : 𝔼) (ha : ‖a‖ = 1) :
    let ν := (μ).map (fun ξ : 𝕊 => (⟪(ξ : 𝔼), a⟫ : ℝ))
    let r := fun t : ℝ => Real.sqrt (1 - t ^ 2)
    (∫ t, (r t) * ((1 - (r t) ^ 2) - 1 / 9) * selfNHNNV2 (r t) ∂ν) =
      90457 / 21021 + 3686029 / 629145600 * Real.pi := by
  intro ν r
  let c : ℕ → ℝ
    | 1 => 8192 / 105
    | 2 => 3179 / 14
    | 3 => -804919 / 3150
    | 4 => -181781 / 336
    | 5 => 27022783 / 126000
    | 6 => 232067 / 672
    | 7 => 11402779 / 252000
    | 8 => -867 / 32
    | 9 => -6991403 / 84000
    | 11 => -561 / 2000
    | _ => 0
  refine self_my_integral a ha (fun r =>
    r * ((1 - r ^ 2) - 1 / 9) * selfNHNNV2 r) 12 c _ ?_ ?_
  · intro x
    norm_num [sum_range_succ, c, selfNHNNV2]
    ring
  · norm_num [sum_range_succ, c, selfWRMoment]
    ring

private theorem nh_nnv2_five (a : 𝔼) (ha : ‖a‖ = 1) :
    let ν := (μ).map (fun ξ : 𝕊 => (⟪(ξ : 𝔼), a⟫ : ℝ))
    let r := fun t : ℝ => Real.sqrt (1 - t ^ 2)
    (∫ t, (r t) * ((1 - (r t) ^ 2) ^ 2 - 6 / 13 * (1 - (r t) ^ 2) + 3 / 143) *
      selfNHNNV2 (r t) ∂ν) =
      2312 / 143143 + 1472975997 / 26240614400 * Real.pi := by
  intro ν r
  let c : ℕ → ℝ
    | 1 => 49152 / 1001
    | 2 => 13005 / 91
    | 3 => -1204279 / 5005
    | 4 => -2293215 / 4004
    | 5 => 5638797 / 14300
    | 6 => 12249843 / 16016
    | 7 => -10671977 / 57200
    | 8 => -1056873 / 2912
    | 9 => -36152019 / 364000
    | 10 => 867 / 32
    | 11 => 30229757 / 364000
    | 13 => 561 / 2000
    | _ => 0
  refine self_my_integral a ha (fun r =>
    r * ((1 - r ^ 2) ^ 2 - 6 / 13 * (1 - r ^ 2) + 3 / 143) *
      selfNHNNV2 r) 14 c _ ?_ ?_
  · intro x
    norm_num [sum_range_succ, c, selfNHNNV2]
    ring
  · norm_num [sum_range_succ, c, selfWRMoment]
    ring

private theorem nh_nnv2_seven (a : 𝔼) (ha : ‖a‖ = 1) :
    let ν := (μ).map (fun ξ : 𝕊 => (⟪(ξ : 𝔼), a⟫ : ℝ))
    let r := fun t : ℝ => Real.sqrt (1 - t ^ 2)
    (∫ t, (r t) * ((1 - (r t) ^ 2) ^ 3 - 15 / 17 * (1 - (r t) ^ 2) ^ 2 +
        3 / 17 * (1 - (r t) ^ 2) - 1 / 221) * selfNHNNV2 (r t) ∂ν) =
      143931591 / 74155294720 * Real.pi := by
  intro ν r
  let c : ℕ → ℝ
    | 1 => 196608 / 7735
    | 2 => 6732 / 91
    | 3 => -6906076 / 38675
    | 4 => -82569 / 182
    | 5 => 178173433 / 386750
    | 6 => 26061 / 26
    | 7 => -194973973 / 386750
    | 8 => -109089 / 112
    | 9 => 409251517 / 3094000
    | 10 => 84813 / 224
    | 11 => 589721 / 4000
    | 12 => -867 / 32
    | 13 => -2320817 / 28000
    | 15 => -561 / 2000
    | _ => 0
  refine self_my_integral a ha (fun r =>
    r * ((1 - r ^ 2) ^ 3 - 15 / 17 * (1 - r ^ 2) ^ 2 +
        3 / 17 * (1 - r ^ 2) - 1 / 221) * selfNHNNV2 r) 16 c _ ?_ ?_
  · intro x
    norm_num [sum_range_succ, c, selfNHNNV2]
    ring
  · norm_num [sum_range_succ, c, selfWRMoment]
    ring

private theorem nh_nnv2_square (a : 𝔼) (ha : ‖a‖ = 1) :
    let ν := (μ).map (fun ξ : 𝕊 => (⟪(ξ : 𝔼), a⟫ : ℝ))
    let r := fun t : ℝ => Real.sqrt (1 - t ^ 2)
    (∫ t, selfNHNNV2 (r t) ^ 2 ∂ν) =
      2515330633607403 / 1863862000000 - 516823207533 / 23488102400 * Real.pi := by
  intro ν r
  let c : ℕ → ℝ
    | 0 => 9437184 / 1225
    | 1 => 10986624 / 245
    | 2 => 50375997669 / 1568000
    | 3 => -23961735909 / 156800
    | 4 => -96769950209 / 784000
    | 5 => 110394575061 / 784000
    | 6 => 18937020132293 / 156800000
    | 7 => 43339659291 / 3136000
    | 8 => -37655906754621 / 784000000
    | 9 => -40708815417 / 784000
    | 10 => 4282710970291 / 784000000
    | 11 => 1945828041 / 448000
    | 12 => 5476403198557 / 784000000
    | 13 => 486387 / 32000
    | 14 => 1311308889 / 28000000
    | 16 => 314721 / 4000000
    | _ => 0
  refine self_my_integral a ha (fun r =>
    selfNHNNV2 r ^ 2) 17 c _ ?_ ?_
  · intro x
    norm_num [sum_range_succ, c, selfNHNNV2]
    ring
  · norm_num [sum_range_succ, c, selfWRMoment]
    ring

/-- The monic projections and squared mass of NNV2. -/
theorem self_nh_raw_nnv2 (a : 𝔼) (ha : ‖a‖ = 1) :
    let ν := (μ).map (fun ξ : 𝕊 => (⟪(ξ : 𝔼), a⟫ : ℝ))
    selfNHRaw ν selfNHNNV2
      (-4335 / 616 + 79123449 / 45875200 * Real.pi)
      (90457 / 21021 + 3686029 / 629145600 * Real.pi)
      (2312 / 143143 + 1472975997 / 26240614400 * Real.pi)
      (143931591 / 74155294720 * Real.pi)
      (2515330633607403 / 1863862000000 - 516823207533 / 23488102400 * Real.pi) := by
  intro ν
  exact ⟨nh_nnv2_one a ha, nh_nnv2_three a ha, nh_nnv2_five a ha,
    nh_nnv2_seven a ha, nh_nnv2_square a ha⟩

end HarmonicMap
