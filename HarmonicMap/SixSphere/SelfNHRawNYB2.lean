module

public import HarmonicMap.SixSphere.SelfMYIntegral
public import HarmonicMap.Defs.SelfNHProfiles
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Raw radial moments of NYB2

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

private theorem nh_nyb2_one (a : 𝔼) (ha : ‖a‖ = 1) :
    let ν := (μ).map (fun ξ : 𝕊 => (⟪(ξ : 𝔼), a⟫ : ℝ))
    let r := fun t : ℝ => Real.sqrt (1 - t ^ 2)
    (∫ t, (r t) * selfNHNYB2 (r t) ∂ν) =
      -1887 / 385 - 2438697381 / 1835008000 * Real.pi := by
  intro ν r
  let c : ℕ → ℝ
    | 1 => 1430673 / 1400
    | 2 => 62271 / 350
    | 3 => -358374287 / 140000
    | 4 => -156621 / 700
    | 5 => 66860987 / 40000
    | 6 => 1887 / 100
    | 7 => -4977421 / 35000
    | 9 => -16269 / 40000
    | _ => 0
  refine self_my_integral a ha (fun r =>
    r * selfNHNYB2 r) 10 c _ ?_ ?_
  · intro x
    norm_num [sum_range_succ, c, selfNHNYB2]
    ring
  · norm_num [sum_range_succ, c, selfWRMoment]
    ring

private theorem nh_nyb2_three (a : 𝔼) (ha : ‖a‖ = 1) :
    let ν := (μ).map (fun ξ : 𝕊 => (⟪(ξ : 𝔼), a⟫ : ℝ))
    let r := fun t : ℝ => Real.sqrt (1 - t ^ 2)
    (∫ t, (r t) * ((1 - (r t) ^ 2) - 1 / 9) * selfNHNYB2 (r t) ∂ν) =
      1575016 / 525525 + 170381883929 / 88080384000 * Real.pi := by
  intro ν r
  let c : ℕ → ℝ
    | 1 => 476891 / 525
    | 2 => 27676 / 175
    | 3 => -1038649999 / 315000
    | 4 => -395641 / 1050
    | 5 => 5097476219 / 1260000
    | 6 => 505087 / 2100
    | 7 => -36246377 / 20160
    | 8 => -1887 / 100
    | 9 => 7447151 / 52500
    | 11 => 16269 / 40000
    | _ => 0
  refine self_my_integral a ha (fun r =>
    r * ((1 - r ^ 2) - 1 / 9) * selfNHNYB2 r) 12 c _ ?_ ?_
  · intro x
    norm_num [sum_range_succ, c, selfNHNYB2]
    ring
  · norm_num [sum_range_succ, c, selfWRMoment]
    ring

private theorem nh_nyb2_five (a : 𝔼) (ha : ‖a‖ = 1) :
    let ν := (μ).map (fun ξ : 𝕊 => (⟪(ξ : 𝔼), a⟫ : ℝ))
    let r := fun t : ℝ => Real.sqrt (1 - t ^ 2)
    (∫ t, (r t) * ((1 - (r t) ^ 2) ^ 2 - 6 / 13 * (1 - (r t) ^ 2) + 3 / 143) *
      selfNHNYB2 (r t) ∂ν) =
      40256 / 3578575 + 3797697664659 / 8396996608000 * Real.pi := by
  intro ν r
  let c : ℕ → ℝ
    | 1 => 2861346 / 5005
    | 2 => 45288 / 455
    | 3 => -375904681 / 125125
    | 4 => -1996446 / 5005
    | 5 => 590110217 / 100100
    | 6 => 26661423 / 50050
    | 7 => -104323257751 / 20020000
    | 8 => -2300253 / 9100
    | 9 => 6879908937 / 3640000
    | 10 => 1887 / 100
    | 11 => -128843531 / 910000
    | 13 => -16269 / 40000
    | _ => 0
  refine self_my_integral a ha (fun r =>
    r * ((1 - r ^ 2) ^ 2 - 6 / 13 * (1 - r ^ 2) + 3 / 143) *
      selfNHNYB2 r) 14 c _ ?_ ?_
  · intro x
    norm_num [sum_range_succ, c, selfNHNYB2]
    ring
  · norm_num [sum_range_succ, c, selfWRMoment]
    ring

private theorem nh_nyb2_seven (a : 𝔼) (ha : ‖a‖ = 1) :
    let ν := (μ).map (fun ξ : 𝕊 => (⟪(ξ : 𝔼), a⟫ : ℝ))
    let r := fun t : ℝ => Real.sqrt (1 - t ^ 2)
    (∫ t, (r t) * ((1 - (r t) ^ 2) ^ 3 - 15 / 17 * (1 - (r t) ^ 2) ^ 2 +
        3 / 17 * (1 - (r t) ^ 2) - 1 / 221) * selfNHNYB2 (r t) ∂ν) =
      1501704902289 / 51908706304000 * Real.pi := by
  intro ν r
  let c : ℕ → ℝ
    | 1 => 11445384 / 38675
    | 2 => 117216 / 2275
    | 3 => -2111654749 / 966875
    | 4 => -718836 / 2275
    | 5 => 24218141879 / 3867500
    | 6 => 226884 / 325
    | 7 => -68405864299 / 7735000
    | 8 => -237429 / 350
    | 9 => 38985438257 / 6188000
    | 10 => 184593 / 700
    | 11 => -9387221509 / 4760000
    | 12 => -1887 / 100
    | 13 => 9894551 / 70000
    | 15 => 16269 / 40000
    | _ => 0
  refine self_my_integral a ha (fun r =>
    r * ((1 - r ^ 2) ^ 3 - 15 / 17 * (1 - r ^ 2) ^ 2 +
        3 / 17 * (1 - r ^ 2) - 1 / 221) * selfNHNYB2 r) 16 c _ ?_ ?_
  · intro x
    norm_num [sum_range_succ, c, selfNHNYB2]
    ring
  · norm_num [sum_range_succ, c, selfWRMoment]
    ring

private theorem nh_nyb2_square (a : 𝔼) (ha : ‖a‖ = 1) :
    let ν := (μ).map (fun ξ : 𝕊 => (⟪(ξ : 𝔼), a⟫ : ℝ))
    let r := fun t : ℝ => Real.sqrt (1 - t ^ 2)
    (∫ t, selfNHNYB2 (r t) ^ 2 ∂ν) =
      8060990660257981223 / 1188212025000000 +
        16145134510270923 / 20552089600000 * Real.pi := by
  intro ν r
  let c : ℕ → ℝ
    | 0 => 2046825232929 / 1960000
    | 1 => 89089438383 / 245000
    | 2 => -72802039193193 / 14000000
    | 3 => -33519997022427 / 24500000
    | 4 => 27690143482024867 / 2800000000
    | 5 => 43581609410133 / 24500000
    | 6 => -172312847749275283 / 19600000000
    | 7 => -87729558157911 / 98000000
    | 8 => 55080589621094629 / 15680000000
    | 9 => 12404533459923 / 98000000
    | 10 => -264870743300581 / 560000000
    | 11 => -72591080367 / 14000000
    | 12 => 147898145096413 / 7840000000
    | 13 => -30699603 / 2000000
    | 14 => 80977662249 / 700000000
    | 16 => 264680361 / 1600000000
    | _ => 0
  refine self_my_integral a ha (fun r =>
    selfNHNYB2 r ^ 2) 17 c _ ?_ ?_
  · intro x
    norm_num [sum_range_succ, c, selfNHNYB2]
    ring
  · norm_num [sum_range_succ, c, selfWRMoment]
    ring

/-- The monic projections and squared mass of NYB2. -/
theorem self_nh_raw_nyb2 (a : 𝔼) (ha : ‖a‖ = 1) :
    let ν := (μ).map (fun ξ : 𝕊 => (⟪(ξ : 𝔼), a⟫ : ℝ))
    selfNHRaw ν selfNHNYB2
      (-1887 / 385 - 2438697381 / 1835008000 * Real.pi)
      (1575016 / 525525 + 170381883929 / 88080384000 * Real.pi)
      (40256 / 3578575 + 3797697664659 / 8396996608000 * Real.pi)
      (1501704902289 / 51908706304000 * Real.pi)
      (8060990660257981223 / 1188212025000000 +
        16145134510270923 / 20552089600000 * Real.pi) := by
  intro ν
  exact ⟨nh_nyb2_one a ha, nh_nyb2_three a ha, nh_nyb2_five a ha,
    nh_nyb2_seven a ha, nh_nyb2_square a ha⟩

end HarmonicMap
