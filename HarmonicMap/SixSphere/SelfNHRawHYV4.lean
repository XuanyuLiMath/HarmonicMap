module

public import HarmonicMap.SixSphere.SelfMYIntegral
public import HarmonicMap.Defs.SelfNHProfiles
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Raw radial moments of HYV4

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

private theorem nh_hyv4_one (a : 𝔼) (ha : ‖a‖ = 1) :
    let ν := (μ).map (fun ξ : 𝕊 => (⟪(ξ : 𝔼), a⟫ : ℝ))
    let r := fun t : ℝ => Real.sqrt (1 - t ^ 2)
    (∫ t, (r t) * selfNHHYV4 (r t) ∂ν) =
      -21919423 / 461373440 * Real.pi := by
  intro ν r
  let c : ℕ → ℝ
    | 1 => 6784 / 55
    | 3 => -934333 / 1650
    | 5 => 3070256 / 4125
    | 7 => -9639371 / 44000
    | 9 => -333251 / 4000
    | 11 => -561 / 2000
    | _ => 0
  refine self_my_integral a ha (fun r =>
    r * selfNHHYV4 r) 12 c _ ?_ ?_
  · intro x
    norm_num [sum_range_succ, c, selfNHHYV4]
    ring
  · norm_num [sum_range_succ, c, selfWRMoment]
    ring

private theorem nh_hyv4_three (a : 𝔼) (ha : ‖a‖ = 1) :
    let ν := (μ).map (fun ξ : 𝕊 => (⟪(ξ : 𝔼), a⟫ : ℝ))
    let r := fun t : ℝ => Real.sqrt (1 - t ^ 2)
    (∫ t, (r t) * ((1 - (r t) ^ 2) - 1 / 9) * selfNHHYV4 (r t) ∂ν) =
      -191781827 / 10380902400 * Real.pi := by
  intro ν r
  let c : ℕ → ℝ
    | 1 => 54272 / 495
    | 3 => -4653172 / 7425
    | 5 => 91169081 / 74250
    | 7 => -46482443 / 49500
    | 9 => 57428251 / 396000
    | 11 => 996761 / 12000
    | 13 => 561 / 2000
    | _ => 0
  refine self_my_integral a ha (fun r =>
    r * ((1 - r ^ 2) - 1 / 9) * selfNHHYV4 r) 14 c _ ?_ ?_
  · intro x
    norm_num [sum_range_succ, c, selfNHHYV4]
    ring
  · norm_num [sum_range_succ, c, selfWRMoment]
    ring

private theorem nh_hyv4_five (a : 𝔼) (ha : ‖a‖ = 1) :
    let ν := (μ).map (fun ξ : 𝕊 => (⟪(ξ : 𝔼), a⟫ : ℝ))
    let r := fun t : ℝ => Real.sqrt (1 - t ^ 2)
    (∫ t, (r t) * ((1 - (r t) ^ 2) ^ 2 - 6 / 13 * (1 - (r t) ^ 2) + 3 / 143) *
      selfNHHYV4 (r t) ∂ν) =
      5882946623 / 527811215360 * Real.pi := by
  intro ν r
  let c : ℕ → ℝ
    | 1 => 108544 / 1573
    | 3 => -11952104 / 23595
    | 5 => 166452406 / 117975
    | 7 => -43271026 / 23595
    | 9 => 40354739 / 39000
    | 11 => -52086363 / 572000
    | 13 => -4309823 / 52000
    | 15 => -561 / 2000
    | _ => 0
  refine self_my_integral a ha (fun r =>
    r * ((1 - r ^ 2) ^ 2 - 6 / 13 * (1 - r ^ 2) + 3 / 143) *
      selfNHHYV4 r) 16 c _ ?_ ?_
  · intro x
    norm_num [sum_range_succ, c, selfNHHYV4]
    ring
  · norm_num [sum_range_succ, c, selfWRMoment]
    ring

private theorem nh_hyv4_seven (a : 𝔼) (ha : ‖a‖ = 1) :
    let ν := (μ).map (fun ξ : 𝕊 => (⟪(ξ : 𝔼), a⟫ : ℝ))
    let r := fun t : ℝ => Real.sqrt (1 - t ^ 2)
    (∫ t, (r t) * ((1 - (r t) ^ 2) ^ 3 - 15 / 17 * (1 - (r t) ^ 2) ^ 2 +
        3 / 17 * (1 - (r t) ^ 2) - 1 / 221) * selfNHHYV4 (r t) ∂ν) =
      27463981811 / 4078541209600 * Real.pi := by
  intro ν r
  let c : ℕ → ℝ
    | 1 => 434176 / 12155
    | 3 => -61647776 / 182325
    | 5 => 68434972 / 53625
    | 7 => -740456836 / 303875
    | 9 => 1770444661 / 729300
    | 11 => -723130561 / 663000
    | 13 => 1894007 / 44000
    | 15 => 2647 / 32
    | 17 => 561 / 2000
    | _ => 0
  refine self_my_integral a ha (fun r =>
    r * ((1 - r ^ 2) ^ 3 - 15 / 17 * (1 - r ^ 2) ^ 2 +
        3 / 17 * (1 - r ^ 2) - 1 / 221) * selfNHHYV4 r) 18 c _ ?_ ?_
  · intro x
    norm_num [sum_range_succ, c, selfNHHYV4]
    ring
  · norm_num [sum_range_succ, c, selfWRMoment]
    ring

private theorem nh_hyv4_square (a : 𝔼) (ha : ‖a‖ = 1) :
    let ν := (μ).map (fun ξ : 𝕊 => (⟪(ξ : 𝔼), a⟫ : ℝ))
    let r := fun t : ℝ => Real.sqrt (1 - t ^ 2)
    (∫ t, selfNHHYV4 (r t) ^ 2 ∂ν) =
      36816681461653868 / 1898032308046875 := by
  intro ν r
  let c : ℕ → ℝ
    | 0 => 46022656 / 3025
    | 2 => -6338515072 / 45375
    | 4 => 274572991157 / 544500
    | 6 => -3052560697928 / 3403125
    | 8 => 425552002164497 / 544500000
    | 10 => -14026008385029 / 60500000
    | 12 => -439711315219541 / 5808000000
    | 14 => 3175585201313 / 88000000
    | 16 => 22604532137 / 3200000
    | 18 => 186953811 / 4000000
    | 20 => 314721 / 4000000
    | _ => 0
  refine self_my_integral a ha (fun r =>
    selfNHHYV4 r ^ 2) 21 c _ ?_ ?_
  · intro x
    norm_num [sum_range_succ, c, selfNHHYV4]
    ring
  · norm_num [sum_range_succ, c, selfWRMoment]

/-- The monic projections and squared mass of HYV4. -/
theorem self_nh_raw_hyv4 (a : 𝔼) (ha : ‖a‖ = 1) :
    let ν := (μ).map (fun ξ : 𝕊 => (⟪(ξ : 𝔼), a⟫ : ℝ))
    selfNHRaw ν selfNHHYV4
      (-21919423 / 461373440 * Real.pi)
      (-191781827 / 10380902400 * Real.pi)
      (5882946623 / 527811215360 * Real.pi)
      (27463981811 / 4078541209600 * Real.pi)
      (36816681461653868 / 1898032308046875) := by
  intro ν
  exact ⟨nh_hyv4_one a ha, nh_hyv4_three a ha, nh_hyv4_five a ha,
    nh_hyv4_seven a ha, nh_hyv4_square a ha⟩

end HarmonicMap
