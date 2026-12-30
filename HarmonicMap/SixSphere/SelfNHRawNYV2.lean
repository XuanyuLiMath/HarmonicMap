module

public import HarmonicMap.SixSphere.SelfMYIntegral
public import HarmonicMap.Defs.SelfNHProfiles
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Raw radial moments of NYV2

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

private theorem nh_nyv2_one (a : 𝔼) (ha : ‖a‖ = 1) :
    let ν := (μ).map (fun ξ : 𝕊 => (⟪(ξ : 𝔼), a⟫ : ℝ))
    let r := fun t : ℝ => Real.sqrt (1 - t ^ 2)
    (∫ t, (r t) * selfNHNYV2 (r t) ∂ν) =
      4335 / 154 - 28193793 / 6553600 * Real.pi := by
  intro ν r
  let c : ℕ → ℝ
    | 1 => 3696 / 5
    | 2 => -28611 / 28
    | 3 => -4896439 / 2800
    | 4 => 71961 / 56
    | 5 => 25450757 / 28000
    | 6 => -867 / 8
    | 7 => 2337449 / 28000
    | 9 => 561 / 2000
    | _ => 0
  refine self_my_integral a ha (fun r =>
    r * selfNHNYV2 r) 10 c _ ?_ ?_
  · intro x
    norm_num [sum_range_succ, c, selfNHNYV2]
    ring
  · norm_num [sum_range_succ, c, selfWRMoment]
    ring

private theorem nh_nyv2_three (a : 𝔼) (ha : ‖a‖ = 1) :
    let ν := (μ).map (fun ξ : 𝕊 => (⟪(ξ : 𝔼), a⟫ : ℝ))
    let r := fun t : ℝ => Real.sqrt (1 - t ^ 2)
    (∫ t, (r t) * ((1 - (r t) ^ 2) - 1 / 9) * selfNHNYV2 (r t) ∂ν) =
      -361828 / 21021 + 6430922203 / 4404019200 * Real.pi := by
  intro ν r
  let c : ℕ → ℝ
    | 1 => 9856 / 15
    | 2 => -6358 / 7
    | 3 => -7224919 / 3150
    | 4 => 181781 / 84
    | 5 => 322142783 / 126000
    | 6 => -232067 / 168
    | 7 => -210357221 / 252000
    | 8 => 867 / 8
    | 9 => -6991403 / 84000
    | 11 => -561 / 2000
    | _ => 0
  refine self_my_integral a ha (fun r =>
    r * ((1 - r ^ 2) - 1 / 9) * selfNHNYV2 r) 12 c _ ?_ ?_
  · intro x
    norm_num [sum_range_succ, c, selfNHNYV2]
    ring
  · norm_num [sum_range_succ, c, selfWRMoment]
    ring

private theorem nh_nyv2_five (a : 𝔼) (ha : ‖a‖ = 1) :
    let ν := (μ).map (fun ξ : 𝕊 => (⟪(ξ : 𝔼), a⟫ : ℝ))
    let r := fun t : ℝ => Real.sqrt (1 - t ^ 2)
    (∫ t, (r t) * ((1 - (r t) ^ 2) ^ 2 - 6 / 13 * (1 - (r t) ^ 2) + 3 / 143) *
      selfNHNYV2 (r t) ∂ν) =
      -9248 / 143143 + 9243215997 / 26240614400 * Real.pi := by
  intro ν r
  let c : ℕ → ℝ
    | 1 => 5376 / 13
    | 2 => -52020 / 91
    | 3 => -814483 / 385
    | 4 => 2293215 / 1001
    | 5 => 394199579 / 100100
    | 6 => -12249843 / 4004
    | 7 => -177343977 / 57200
    | 8 => 1056873 / 728
    | 9 => 284167981 / 364000
    | 10 => -867 / 8
    | 11 => 30229757 / 364000
    | 13 => 561 / 2000
    | _ => 0
  refine self_my_integral a ha (fun r =>
    r * ((1 - r ^ 2) ^ 2 - 6 / 13 * (1 - r ^ 2) + 3 / 143) *
      selfNHNYV2 r) 14 c _ ?_ ?_
  · intro x
    norm_num [sum_range_succ, c, selfNHNYV2]
    ring
  · norm_num [sum_range_succ, c, selfWRMoment]
    ring

private theorem nh_nyv2_seven (a : 𝔼) (ha : ‖a‖ = 1) :
    let ν := (μ).map (fun ξ : 𝕊 => (⟪(ξ : 𝔼), a⟫ : ℝ))
    let r := fun t : ℝ => Real.sqrt (1 - t ^ 2)
    (∫ t, (r t) * ((1 - (r t) ^ 2) ^ 3 - 15 / 17 * (1 - (r t) ^ 2) ^ 2 +
        3 / 17 * (1 - (r t) ^ 2) - 1 / 221) * selfNHNYV2 (r t) ∂ν) =
      10221217137 / 519087063040 * Real.pi := by
  intro ν r
  let c : ℕ → ℝ
    | 1 => 236544 / 1105
    | 2 => -26928 / 91
    | 3 => -59946076 / 38675
    | 4 => 165138 / 91
    | 5 => 1662013433 / 386750
    | 6 => -52122 / 13
    | 7 => -2205033973 / 386750
    | 8 => 109089 / 28
    | 9 => 11001651517 / 3094000
    | 10 => -84813 / 56
    | 11 => -2930279 / 4000
    | 12 => 867 / 8
    | 13 => -2320817 / 28000
    | 15 => -561 / 2000
    | _ => 0
  refine self_my_integral a ha (fun r =>
    r * ((1 - r ^ 2) ^ 3 - 15 / 17 * (1 - r ^ 2) ^ 2 +
        3 / 17 * (1 - r ^ 2) - 1 / 221) * selfNHNYV2 r) 16 c _ ?_ ?_
  · intro x
    norm_num [sum_range_succ, c, selfNHNYV2]
    ring
  · norm_num [sum_range_succ, c, selfWRMoment]
    ring

private theorem nh_nyv2_square (a : 𝔼) (ha : ‖a‖ = 1) :
    let ν := (μ).map (fun ξ : 𝕊 => (⟪(ξ : 𝔼), a⟫ : ℝ))
    let r := fun t : ℝ => Real.sqrt (1 - t ^ 2)
    (∫ t, selfNHNYV2 (r t) ^ 2 ∂ν) =
      16766341190860823 / 698948250000 - 148996432747269 / 41104179200 * Real.pi := by
  intro ν r
  let c : ℕ → ℝ
    | 0 => 13660416 / 25
    | 1 => -7553304 / 5
    | 2 => -151037674491 / 98000
    | 3 => 214563015909 / 39200
    | 4 => 2784348986477 / 1568000
    | 5 => -1276370855061 / 196000
    | 6 => -46368293749583 / 39200000
    | 7 => 1994873300709 / 784000
    | 8 => 200796966391629 / 784000000
    | 9 => 3323775417 / 196000
    | 10 => 63709375304833 / 392000000
    | 11 => -1945828041 / 112000
    | 12 => 5863448318557 / 784000000
    | 13 => -486387 / 8000
    | 14 => 1311308889 / 28000000
    | 16 => 314721 / 4000000
    | _ => 0
  refine self_my_integral a ha (fun r =>
    selfNHNYV2 r ^ 2) 17 c _ ?_ ?_
  · intro x
    norm_num [sum_range_succ, c, selfNHNYV2]
    ring
  · norm_num [sum_range_succ, c, selfWRMoment]
    ring

/-- The monic projections and squared mass of NYV2. -/
theorem self_nh_raw_nyv2 (a : 𝔼) (ha : ‖a‖ = 1) :
    let ν := (μ).map (fun ξ : 𝕊 => (⟪(ξ : 𝔼), a⟫ : ℝ))
    selfNHRaw ν selfNHNYV2
      (4335 / 154 - 28193793 / 6553600 * Real.pi)
      (-361828 / 21021 + 6430922203 / 4404019200 * Real.pi)
      (-9248 / 143143 + 9243215997 / 26240614400 * Real.pi)
      (10221217137 / 519087063040 * Real.pi)
      (16766341190860823 / 698948250000 - 148996432747269 / 41104179200 * Real.pi) := by
  intro ν
  exact ⟨nh_nyv2_one a ha, nh_nyv2_three a ha, nh_nyv2_five a ha,
    nh_nyv2_seven a ha, nh_nyv2_square a ha⟩

end HarmonicMap
