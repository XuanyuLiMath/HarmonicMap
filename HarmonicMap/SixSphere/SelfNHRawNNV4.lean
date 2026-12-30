module

public import HarmonicMap.SixSphere.SelfMYIntegral
public import HarmonicMap.Defs.SelfNHProfiles
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Raw radial moments of NNV4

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

private theorem nh_nnv4_one (a : 𝔼) (ha : ‖a‖ = 1) :
    let ν := (μ).map (fun ξ : 𝕊 => (⟪(ξ : 𝔼), a⟫ : ℝ))
    let r := fun t : ℝ => Real.sqrt (1 - t ^ 2)
    (∫ t, (r t) * selfNHNNV4 (r t) ∂ν) =
      -1156 / 33033 - 38508223 / 461373440 * Real.pi := by
  intro ν r
  let c : ℕ → ℝ
    | 1 => 8192 / 165
    | 2 => 289 / 2
    | 3 => -326333 / 1650
    | 4 => -4913 / 11
    | 5 => 859256 / 4125
    | 6 => 118779 / 352
    | 7 => 920629 / 44000
    | 8 => -867 / 32
    | 9 => -333251 / 4000
    | 11 => -561 / 2000
    | _ => 0
  refine self_my_integral a ha (fun r =>
    r * selfNHNNV4 r) 12 c _ ?_ ?_
  · intro x
    norm_num [sum_range_succ, c, selfNHNNV4]
    ring
  · norm_num [sum_range_succ, c, selfWRMoment]
    ring

private theorem nh_nnv4_three (a : 𝔼) (ha : ‖a‖ = 1) :
    let ν := (μ).map (fun ξ : 𝕊 => (⟪(ξ : 𝔼), a⟫ : ℝ))
    let r := fun t : ℝ => Real.sqrt (1 - t ^ 2)
    (∫ t, (r t) * ((1 - (r t) ^ 2) - 1 / 9) * selfNHNNV4 (r t) ∂ν) =
      -102884 / 297297 + 550106173 / 10380902400 * Real.pi := by
  intro ν r
  let c : ℕ → ℝ
    | 1 => 65536 / 1485
    | 2 => 1156 / 9
    | 3 => -1673972 / 7425
    | 4 => -107219 / 198
    | 5 => 28433081 / 74250
    | 6 => 8959 / 12
    | 7 => -9390443 / 49500
    | 8 => -381769 / 1056
    | 9 => -37611749 / 396000
    | 10 => 867 / 32
    | 11 => 996761 / 12000
    | 13 => 561 / 2000
    | _ => 0
  refine self_my_integral a ha (fun r =>
    r * ((1 - r ^ 2) - 1 / 9) * selfNHNNV4 r) 14 c _ ?_ ?_
  · intro x
    norm_num [sum_range_succ, c, selfNHNNV4]
    ring
  · norm_num [sum_range_succ, c, selfWRMoment]
    ring

private theorem nh_nnv4_five (a : 𝔼) (ha : ‖a‖ = 1) :
    let ν := (μ).map (fun ξ : 𝕊 => (⟪(ξ : 𝔼), a⟫ : ℝ))
    let r := fun t : ℝ => Real.sqrt (1 - t ^ 2)
    (∫ t, (r t) * ((1 - (r t) ^ 2) ^ 2 - 6 / 13 * (1 - (r t) ^ 2) + 3 / 143) *
      selfNHNNV4 (r t) ∂ν) =
      262888 / 1574573 + 1385282623 / 527811215360 * Real.pi := by
  intro ν r
  let c : ℕ → ℝ
    | 1 => 131072 / 4719
    | 2 => 11560 / 143
    | 3 => -1470968 / 7865
    | 4 => -742730 / 1573
    | 5 => 55502006 / 117975
    | 6 => 1605106 / 1573
    | 7 => -3983942 / 7865
    | 8 => -102017 / 104
    | 9 => 5050739 / 39000
    | 10 => 1734867 / 4576
    | 11 => 85193637 / 572000
    | 12 => -867 / 32
    | 13 => -4309823 / 52000
    | 15 => -561 / 2000
    | _ => 0
  refine self_my_integral a ha (fun r =>
    r * ((1 - r ^ 2) ^ 2 - 6 / 13 * (1 - r ^ 2) + 3 / 143) *
      selfNHNNV4 r) 16 c _ ?_ ?_
  · intro x
    norm_num [sum_range_succ, c, selfNHNNV4]
    ring
  · norm_num [sum_range_succ, c, selfWRMoment]
    ring

private theorem nh_nnv4_seven (a : 𝔼) (ha : ‖a‖ = 1) :
    let ν := (μ).map (fun ξ : 𝕊 => (⟪(ξ : 𝔼), a⟫ : ℝ))
    let r := fun t : ℝ => Real.sqrt (1 - t ^ 2)
    (∫ t, (r t) * ((1 - (r t) ^ 2) ^ 3 - 15 / 17 * (1 - (r t) ^ 2) ^ 2 +
        3 / 17 * (1 - (r t) ^ 2) - 1 / 221) * selfNHNNV4 (r t) ∂ν) =
      192 / 247247 + 930248447 / 313733939200 * Real.pi := by
  intro ν r
  let c : ℕ → ℝ
    | 1 => 524288 / 36465
    | 2 => 544 / 13
    | 3 => -23222176 / 182325
    | 4 => -47668 / 143
    | 5 => 405378524 / 911625
    | 6 => 147900 / 143
    | 7 => -689634508 / 911625
    | 8 => -900643 / 572
    | 9 => 426806261 / 729300
    | 10 => 105553 / 88
    | 11 => -30802561 / 663000
    | 12 => -138975 / 352
    | 13 => -8665993 / 44000
    | 14 => 867 / 32
    | 15 => 2647 / 32
    | 17 => 561 / 2000
    | _ => 0
  refine self_my_integral a ha (fun r =>
    r * ((1 - r ^ 2) ^ 3 - 15 / 17 * (1 - r ^ 2) ^ 2 +
        3 / 17 * (1 - r ^ 2) - 1 / 221) * selfNHNNV4 r) 18 c _ ?_ ?_
  · intro x
    norm_num [sum_range_succ, c, selfNHNNV4]
    ring
  · norm_num [sum_range_succ, c, selfWRMoment]
    ring

private theorem nh_nnv4_square (a : 𝔼) (ha : ‖a‖ = 1) :
    let ν := (μ).map (fun ξ : 𝕊 => (⟪(ξ : 𝔼), a⟫ : ℝ))
    let r := fun t : ℝ => Real.sqrt (1 - t ^ 2)
    (∫ t, selfNHNNV4 (r t) ^ 2 ∂ν) =
      453839336326531097 / 7592129232187500 - 1210380211847 / 1624034508800 * Real.pi := by
  intro ν r
  let c : ℕ → ℝ
    | 0 => 67108864 / 27225
    | 1 => 2367488 / 165
    | 2 => 676016381 / 544500
    | 3 => -614119509 / 6050
    | 4 => -12573945293 / 181500
    | 5 => 4089438723 / 15125
    | 6 => 23597107212229 / 108900000
    | 7 => -229555718027 / 726000
    | 8 => -4805461708004 / 17015625
    | 9 => 26264276939 / 242000
    | 10 => 1043766696105091 / 5808000000
    | 11 => 597629515511 / 7744000
    | 12 => -304601408526791 / 5808000000
    | 13 => -502562619 / 8800
    | 14 => -504971674499 / 176000000
    | 15 => 276813159 / 64000
    | 16 => 22173684137 / 3200000
    | 17 => 486387 / 32000
    | 18 => 186953811 / 4000000
    | 20 => 314721 / 4000000
    | _ => 0
  refine self_my_integral a ha (fun r =>
    selfNHNNV4 r ^ 2) 21 c _ ?_ ?_
  · intro x
    norm_num [sum_range_succ, c, selfNHNNV4]
    ring
  · norm_num [sum_range_succ, c, selfWRMoment]
    ring

/-- The monic projections and squared mass of NNV4. -/
theorem self_nh_raw_nnv4 (a : 𝔼) (ha : ‖a‖ = 1) :
    let ν := (μ).map (fun ξ : 𝕊 => (⟪(ξ : 𝔼), a⟫ : ℝ))
    selfNHRaw ν selfNHNNV4
      (-1156 / 33033 - 38508223 / 461373440 * Real.pi)
      (-102884 / 297297 + 550106173 / 10380902400 * Real.pi)
      (262888 / 1574573 + 1385282623 / 527811215360 * Real.pi)
      (192 / 247247 + 930248447 / 313733939200 * Real.pi)
      (453839336326531097 / 7592129232187500 - 1210380211847 / 1624034508800 * Real.pi) := by
  intro ν
  exact ⟨nh_nnv4_one a ha, nh_nnv4_three a ha, nh_nnv4_five a ha,
    nh_nnv4_seven a ha, nh_nnv4_square a ha⟩

end HarmonicMap
