module

public import HarmonicMap.SixSphere.SelfMYIntegral
public import HarmonicMap.Defs.SelfNHProfiles
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Raw radial moments of NYV4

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

private theorem nh_nyv4_one (a : 𝔼) (ha : ‖a‖ = 1) :
    let ν := (μ).map (fun ξ : 𝕊 => (⟪(ξ : 𝔼), a⟫ : ℝ))
    let r := fun t : ℝ => Real.sqrt (1 - t ^ 2)
    (∫ t, (r t) * selfNHNYV4 (r t) ∂ν) =
      4624 / 33033 + 44435777 / 461373440 * Real.pi := by
  intro ν r
  let c : ℕ → ℝ
    | 1 => 6272 / 15
    | 2 => -578
    | 3 => -1122111 / 550
    | 4 => 19652 / 11
    | 5 => 11914256 / 4125
    | 6 => -118779 / 88
    | 7 => -51879371 / 44000
    | 8 => 867 / 8
    | 9 => -333251 / 4000
    | 11 => -561 / 2000
    | _ => 0
  refine self_my_integral a ha (fun r =>
    r * selfNHNYV4 r) 12 c _ ?_ ?_
  · intro x
    norm_num [sum_range_succ, c, selfNHNYV4]
    ring
  · norm_num [sum_range_succ, c, selfWRMoment]
    ring

private theorem nh_nyv4_three (a : 𝔼) (ha : ‖a‖ = 1) :
    let ν := (μ).map (fun ξ : 𝕊 => (⟪(ξ : 𝔼), a⟫ : ℝ))
    let r := fun t : ℝ => Real.sqrt (1 - t ^ 2)
    (∫ t, (r t) * ((1 - (r t) ^ 2) - 1 / 9) * selfNHNYV4 (r t) ∂ν) =
      411536 / 297297 - 3159333827 / 10380902400 * Real.pi := by
  intro ν r
  let c : ℕ → ℝ
    | 1 => 50176 / 135
    | 2 => -4624 / 9
    | 3 => -1841108 / 825
    | 4 => 214438 / 99
    | 5 => 342113081 / 74250
    | 6 => -8959 / 3
    | 7 => -194850443 / 49500
    | 8 => 381769 / 264
    | 9 => 437588251 / 396000
    | 10 => -867 / 8
    | 11 => 996761 / 12000
    | 13 => 561 / 2000
    | _ => 0
  refine self_my_integral a ha (fun r =>
    r * ((1 - r ^ 2) - 1 / 9) * selfNHNYV4 r) 14 c _ ?_ ?_
  · intro x
    norm_num [sum_range_succ, c, selfNHNYV4]
    ring
  · norm_num [sum_range_succ, c, selfWRMoment]
    ring

private theorem nh_nyv4_five (a : 𝔼) (ha : ‖a‖ = 1) :
    let ν := (μ).map (fun ξ : 𝕊 => (⟪(ξ : 𝔼), a⟫ : ℝ))
    let r := fun t : ℝ => Real.sqrt (1 - t ^ 2)
    (∫ t, (r t) * ((1 - (r t) ^ 2) ^ 2 - 6 / 13 * (1 - (r t) ^ 2) + 3 / 143) *
      selfNHNYV4 (r t) ∂ν) =
      -1051552 / 1574573 + 1836430971 / 40600862720 * Real.pi := by
  intro ν r
  let c : ℕ → ℝ
    | 1 => 100352 / 429
    | 2 => -46240 / 143
    | 3 => -42108904 / 23595
    | 4 => 2970920 / 1573
    | 5 => 203418002 / 39325
    | 6 => -6420424 / 1573
    | 7 => -168547826 / 23595
    | 8 => 102017 / 26
    | 9 => 181570739 / 39000
    | 10 => -1734867 / 1144
    | 11 => -601206363 / 572000
    | 12 => 867 / 8
    | 13 => -4309823 / 52000
    | 15 => -561 / 2000
    | _ => 0
  refine self_my_integral a ha (fun r =>
    r * ((1 - r ^ 2) ^ 2 - 6 / 13 * (1 - r ^ 2) + 3 / 143) *
      selfNHNYV4 r) 16 c _ ?_ ?_
  · intro x
    norm_num [sum_range_succ, c, selfNHNYV4]
    ring
  · norm_num [sum_range_succ, c, selfWRMoment]
    ring

private theorem nh_nyv4_seven (a : 𝔼) (ha : ‖a‖ = 1) :
    let ν := (μ).map (fun ξ : 𝕊 => (⟪(ξ : 𝔼), a⟫ : ℝ))
    let r := fun t : ℝ => Real.sqrt (1 - t ^ 2)
    (∫ t, (r t) * ((1 - (r t) ^ 2) ^ 3 - 15 / 17 * (1 - (r t) ^ 2) ^ 2 +
        3 / 17 * (1 - (r t) ^ 2) - 1 / 221) * selfNHNYV4 (r t) ∂ν) =
      -768 / 247247 + 88946989811 / 4078541209600 * Real.pi := by
  intro ν r
  let c : ℕ → ℝ
    | 1 => 401408 / 3315
    | 2 => -2176 / 13
    | 3 => -71783392 / 60775
    | 4 => 190672 / 143
    | 5 => 4195458524 / 911625
    | 6 => -591600 / 143
    | 7 => -491077324 / 53625
    | 8 => 900643 / 143
    | 9 => 2381666087 / 243100
    | 10 => -105553 / 22
    | 11 => -3492442561 / 663000
    | 12 => 138975 / 88
    | 13 => 44134007 / 44000
    | 14 => -867 / 8
    | 15 => 2647 / 32
    | 17 => 561 / 2000
    | _ => 0
  refine self_my_integral a ha (fun r =>
    r * ((1 - r ^ 2) ^ 3 - 15 / 17 * (1 - r ^ 2) ^ 2 +
        3 / 17 * (1 - r ^ 2) - 1 / 221) * selfNHNYV4 r) 18 c _ ?_ ?_
  · intro x
    norm_num [sum_range_succ, c, selfNHNYV4]
    ring
  · norm_num [sum_range_succ, c, selfWRMoment]
    ring

private theorem nh_nyv4_square (a : 𝔼) (ha : ‖a‖ = 1) :
    let ν := (μ).map (fun ξ : 𝕊 => (⟪(ξ : 𝔼), a⟫ : ℝ))
    let r := fun t : ℝ => Real.sqrt (1 - t ^ 2)
    (∫ t, selfNHNYV4 (r t) ^ 2 ∂ν) =
      2180675126749316368 / 1898032308046875 - 65277375948153 / 406008627200 * Real.pi := by
  intro ν r
  let c : ℕ → ℝ
    | 0 => 39337984 / 225
    | 1 => -7250432 / 15
    | 2 => -1886594564 / 1375
    | 3 => 3178313914 / 825
    | 4 => 2457094189301 / 544500
    | 5 => -533495064676 / 45375
    | 6 => -18194017821977 / 2268750
    | 7 => 3136572038027 / 181500
    | 8 => 4429854926634497 / 544500000
    | 9 => -747531691939 / 60500
    | 10 => -1547200380362299 / 363000000
    | 11 => 6798504724489 / 1936000
    | 12 => 3586673827384459 / 5808000000
    | 13 => -69657381 / 2200
    | 14 => 18179834824313 / 88000000
    | 15 => -276813159 / 16000
    | 16 => 24327924137 / 3200000
    | 17 => -486387 / 8000
    | 18 => 186953811 / 4000000
    | 20 => 314721 / 4000000
    | _ => 0
  refine self_my_integral a ha (fun r =>
    selfNHNYV4 r ^ 2) 21 c _ ?_ ?_
  · intro x
    norm_num [sum_range_succ, c, selfNHNYV4]
    ring
  · norm_num [sum_range_succ, c, selfWRMoment]
    ring

/-- The monic projections and squared mass of NYV4. -/
theorem self_nh_raw_nyv4 (a : 𝔼) (ha : ‖a‖ = 1) :
    let ν := (μ).map (fun ξ : 𝕊 => (⟪(ξ : 𝔼), a⟫ : ℝ))
    selfNHRaw ν selfNHNYV4
      (4624 / 33033 + 44435777 / 461373440 * Real.pi)
      (411536 / 297297 - 3159333827 / 10380902400 * Real.pi)
      (-1051552 / 1574573 + 1836430971 / 40600862720 * Real.pi)
      (-768 / 247247 + 88946989811 / 4078541209600 * Real.pi)
      (2180675126749316368 / 1898032308046875 - 65277375948153 / 406008627200 * Real.pi) := by
  intro ν
  exact ⟨nh_nyv4_one a ha, nh_nyv4_three a ha, nh_nyv4_five a ha,
    nh_nyv4_seven a ha, nh_nyv4_square a ha⟩

end HarmonicMap
