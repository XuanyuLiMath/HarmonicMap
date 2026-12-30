module

public import HarmonicMap.SixSphere.SelfMYIntegral
public import HarmonicMap.Defs.SelfNHProfiles
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Raw radial moments of RYB0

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

private theorem nh_ryb0_one (a : 𝔼) (ha : ‖a‖ = 1) :
    let ν := (μ).map (fun ξ : 𝕊 => (⟪(ξ : 𝔼), a⟫ : ℝ))
    let r := fun t : ℝ => Real.sqrt (1 - t ^ 2)
    (∫ t, (r t) * selfNHRYB0 (r t) ∂ν) =
      1957308223544469 / 4004000000000 + 12021082113 / 131072000 * Real.pi := by
  intro ν r
  let c : ℕ → ℝ
    | 1 => 621291 / 400
    | 2 => 47415349179 / 64000000
    | 3 => -61407479 / 40000
    | 4 => -522218352591 / 6400000000
    | 5 => 2611213 / 20000
    | 6 => -33892946019 / 250000000
    | 7 => 16269 / 40000
    | 8 => 1905194097 / 128000000
    | 10 => 4915162791 / 8000000000
    | 12 => -27380727 / 32000000000
    | _ => 0
  refine self_my_integral a ha (fun r =>
    r * selfNHRYB0 r) 13 c _ ?_ ?_
  · intro x
    norm_num [sum_range_succ, c, selfNHRYB0]
    ring
  · norm_num [sum_range_succ, c, selfWRMoment]
    ring

private theorem nh_ryb0_three (a : 𝔼) (ha : ‖a‖ = 1) :
    let ν := (μ).map (fun ξ : 𝕊 => (⟪(ξ : 𝔼), a⟫ : ℝ))
    let r := fun t : ℝ => Real.sqrt (1 - t ^ 2)
    (∫ t, (r t) * ((1 - (r t) ^ 2) - 1 / 9) * selfNHRYB0 (r t) ∂ν) =
      76535950382263 / 19019000000000 + 7748436763 / 786432000 * Real.pi := by
  intro ν r
  let c : ℕ → ℝ
    | 1 => 207097 / 150
    | 2 => 5268372131 / 8000000
    | 3 => -262605433 / 90000
    | 4 => -1301432252273 / 1600000000
    | 5 => 594446719 / 360000
    | 6 => -1245172317429 / 32000000000
    | 7 => -7811947 / 60000
    | 8 => 297604597277 / 2000000000
    | 9 => -16269 / 40000
    | 10 => -229411194941 / 16000000000
    | 12 => -4921247397 / 8000000000
    | 14 => 27380727 / 32000000000
    | _ => 0
  refine self_my_integral a ha (fun r =>
    r * ((1 - r ^ 2) - 1 / 9) * selfNHRYB0 r) 15 c _ ?_ ?_
  · intro x
    norm_num [sum_range_succ, c, selfNHRYB0]
    ring
  · norm_num [sum_range_succ, c, selfWRMoment]
    ring

private theorem nh_ryb0_five (a : 𝔼) (ha : ‖a‖ = 1) :
    let ν := (μ).map (fun ξ : 𝕊 => (⟪(ξ : 𝔼), a⟫ : ℝ))
    let r := fun t : ℝ => Real.sqrt (1 - t ^ 2)
    (∫ t, (r t) * ((1 - (r t) ^ 2) ^ 2 - 6 / 13 * (1 - (r t) ^ 2) + 3 / 143) *
      selfNHRYB0 (r t) ∂ν) =
      -369642465189 / 6070796875000 + 262824737979 / 599785472000 * Real.pi := by
  intro ν r
  let c : ℕ → ℝ
    | 1 => 56481 / 65
    | 2 => 4310486289 / 10400000
    | 3 => -58065626 / 17875
    | 4 => -847589961051 / 715000000
    | 5 => 51845229 / 13000
    | 6 => 90439347172851 / 114400000000
    | 7 => -69432879 / 40000
    | 8 => 1905055753023 / 14080000000
    | 9 => 33783079 / 260000
    | 10 => -8222605763337 / 52000000000
    | 11 => 16269 / 40000
    | 12 => 579846865941 / 41600000000
    | 14 => 32017009959 / 52000000000
    | 16 => -27380727 / 32000000000
    | _ => 0
  refine self_my_integral a ha (fun r =>
    r * ((1 - r ^ 2) ^ 2 - 6 / 13 * (1 - r ^ 2) + 3 / 143) *
      selfNHRYB0 r) 17 c _ ?_ ?_
  · intro x
    norm_num [sum_range_succ, c, selfNHRYB0]
    ring
  · norm_num [sum_range_succ, c, selfWRMoment]
    ring

private theorem nh_ryb0_seven (a : 𝔼) (ha : ‖a‖ = 1) :
    let ν := (μ).map (fun ξ : 𝕊 => (⟪(ξ : 𝔼), a⟫ : ℝ))
    let r := fun t : ℝ => Real.sqrt (1 - t ^ 2)
    (∫ t, (r t) * ((1 - (r t) ^ 2) ^ 3 - 15 / 17 * (1 - (r t) ^ 2) ^ 2 +
        3 / 17 * (1 - (r t) ^ 2) - 1 / 221) * selfNHRYB0 (r t) ∂ν) =
      -357582315243 / 755262320312500 + 65818380603 / 1853882368000 * Real.pi := by
  intro ν r
  let c : ℕ → ℝ
    | 1 => 2485164 / 5525
    | 2 => 2789138187 / 13000000
    | 3 => -728573683 / 276250
    | 4 => -213911321967 / 200000000
    | 5 => 6071223439 / 1105000
    | 6 => 85530892089267 / 52000000000
    | 7 => -324246963 / 65000
    | 8 => -37333494349821 / 52000000000
    | 9 => 1231544023 / 680000
    | 10 => -150646458033 / 665600000
    | 11 => -2593987 / 20000
    | 12 => 8643643314741 / 52000000000
    | 13 => -16269 / 40000
    | 14 => -217312774497 / 16000000000
    | 16 => -492965847 / 800000000
    | 18 => 27380727 / 32000000000
    | _ => 0
  refine self_my_integral a ha (fun r =>
    r * ((1 - r ^ 2) ^ 3 - 15 / 17 * (1 - r ^ 2) ^ 2 +
        3 / 17 * (1 - r ^ 2) - 1 / 221) * selfNHRYB0 r) 19 c _ ?_ ?_
  · intro x
    norm_num [sum_range_succ, c, selfNHRYB0]
    ring
  · norm_num [sum_range_succ, c, selfWRMoment]
    ring

private theorem nh_ryb0_square (a : 𝔼) (ha : ‖a‖ = 1) :
    let ν := (μ).map (fun ξ : 𝕊 => (⟪(ξ : 𝔼), a⟫ : ℝ))
    let r := fun t : ℝ => Real.sqrt (1 - t ^ 2)
    (∫ t, selfNHRYB0 (r t) ^ 2 ∂ν) =
      7746293415048241854539328050399 / 17497480000000000000000000 +
        117759159785405284838849529 / 1073741824000000000000 * Real.pi := by
  intro ν r
  let c : ℕ → ℝ
    | 0 => 386002506681 / 160000
    | 1 => 29458729706770089 / 12800000000
    | 2 => -17285564648352672025959 / 4096000000000000
    | 3 => -1618053310743362361 / 640000000000
    | 4 => 540974224099881643627211 / 204800000000000000
    | 5 => 2923529003063499249 / 128000000000000
    | 6 => -24323246961343147601799839 / 40960000000000000000
    | 7 => 141372676383049681299 / 320000000000000
    | 8 => 767695809651609812198039 / 12800000000000000000
    | 9 => -50725708436067536277 / 640000000000000
    | 10 => 4343618362081263735496281 / 256000000000000000000
    | 11 => 301960469508770259 / 160000000000000
    | 12 => -52955617547242559109303 / 12800000000000000000
    | 13 => 112106577925084347 / 640000000000000
    | 14 => 28207889951317624536687 / 512000000000000000000
    | 15 => 88432656601707 / 320000000000000
    | 16 => 1185390607935657203883 / 64000000000000000000
    | 17 => -445457047563 / 640000000000000
    | 18 => 90114601116627573849 / 256000000000000000000
    | 20 => -134580730540929057 / 128000000000000000000
    | 22 => 749704211048529 / 1024000000000000000000
    | _ => 0
  refine self_my_integral a ha (fun r =>
    selfNHRYB0 r ^ 2) 23 c _ ?_ ?_
  · intro x
    norm_num [sum_range_succ, c, selfNHRYB0]
    ring
  · norm_num [sum_range_succ, c, selfWRMoment]
    ring

/-- The monic projections and squared mass of RYB0. -/
theorem self_nh_raw_ryb0 (a : 𝔼) (ha : ‖a‖ = 1) :
    let ν := (μ).map (fun ξ : 𝕊 => (⟪(ξ : 𝔼), a⟫ : ℝ))
    selfNHRaw ν selfNHRYB0
      (1957308223544469 / 4004000000000 + 12021082113 / 131072000 * Real.pi)
      (76535950382263 / 19019000000000 + 7748436763 / 786432000 * Real.pi)
      (-369642465189 / 6070796875000 + 262824737979 / 599785472000 * Real.pi)
      (-357582315243 / 755262320312500 + 65818380603 / 1853882368000 * Real.pi)
      (7746293415048241854539328050399 / 17497480000000000000000000 +
        117759159785405284838849529 / 1073741824000000000000 * Real.pi) := by
  intro ν
  exact ⟨nh_ryb0_one a ha, nh_ryb0_three a ha, nh_ryb0_five a ha,
    nh_ryb0_seven a ha, nh_ryb0_square a ha⟩

end HarmonicMap
