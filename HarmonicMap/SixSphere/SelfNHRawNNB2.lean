module

public import HarmonicMap.SixSphere.SelfMYIntegral
public import HarmonicMap.Defs.SelfNHProfiles
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Raw radial moments of NNB2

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

private theorem nh_nnb2_one (a : 𝔼) (ha : ‖a‖ = 1) :
    let ν := (μ).map (fun ξ : 𝕊 => (⟪(ξ : 𝔼), a⟫ : ℝ))
    let r := fun t : ℝ => Real.sqrt (1 - t ^ 2)
    (∫ t, (r t) * selfNHNNB2 (r t) ∂ν) =
      1887 / 1540 + 7367702619 / 1835008000 * Real.pi := by
  intro ν r
  let c : ℕ → ℝ
    | 1 => 347673 / 1400
    | 2 => -62271 / 1400
    | 3 => -9132041 / 20000
    | 4 => 156621 / 2800
    | 5 => -4873091 / 280000
    | 6 => -1887 / 400
    | 7 => 8672579 / 35000
    | 9 => -16269 / 40000
    | _ => 0
  refine self_my_integral a ha (fun r =>
    r * selfNHNNB2 r) 10 c _ ?_ ?_
  · intro x
    norm_num [sum_range_succ, c, selfNHNNB2]
    ring
  · norm_num [sum_range_succ, c, selfWRMoment]
    ring

private theorem nh_nnb2_three (a : 𝔼) (ha : ‖a‖ = 1) :
    let ν := (μ).map (fun ξ : 𝕊 => (⟪(ξ : 𝔼), a⟫ : ℝ))
    let r := fun t : ℝ => Real.sqrt (1 - t ^ 2)
    (∫ t, (r t) * ((1 - (r t) ^ 2) - 1 / 9) * selfNHNNB2 (r t) ∂ν) =
      -393754 / 525525 + 30557883929 / 88080384000 * Real.pi := by
  intro ν r
  let c : ℕ → ℝ
    | 1 => 115891 / 525
    | 2 => -6919 / 175
    | 3 => -206074999 / 315000
    | 4 => 395641 / 4200
    | 5 => 555826219 / 1260000
    | 6 => -505087 / 8400
    | 7 => 4791223 / 20160
    | 8 => 1887 / 400
    | 9 => -13027849 / 52500
    | 11 => 16269 / 40000
    | _ => 0
  refine self_my_integral a ha (fun r =>
    r * ((1 - r ^ 2) - 1 / 9) * selfNHNNB2 r) 12 c _ ?_ ?_
  · intro x
    norm_num [sum_range_succ, c, selfNHNNB2]
    ring
  · norm_num [sum_range_succ, c, selfWRMoment]
    ring

private theorem nh_nnb2_five (a : 𝔼) (ha : ‖a‖ = 1) :
    let ν := (μ).map (fun ξ : 𝕊 => (⟪(ξ : 𝔼), a⟫ : ℝ))
    let r := fun t : ℝ => Real.sqrt (1 - t ^ 2)
    (∫ t, (r t) * ((1 - (r t) ^ 2) ^ 2 - 6 / 13 * (1 - (r t) ^ 2) + 3 / 143) *
      selfNHNNB2 (r t) ∂ν) =
      -10064 / 3578575 + 1256292064659 / 8396996608000 * Real.pi := by
  intro ν r
  let c : ℕ → ℝ
    | 1 => 695346 / 5005
    | 2 => -11322 / 455
    | 3 => -6135937 / 9625
    | 4 => 998223 / 10010
    | 5 => 7246209 / 7700
    | 6 => -26661423 / 200200
    | 7 => -5829907751 / 20020000
    | 8 => 2300253 / 36400
    | 9 => -1451791063 / 3640000
    | 10 => -1887 / 400
    | 11 => 226056469 / 910000
    | 13 => -16269 / 40000
    | _ => 0
  refine self_my_integral a ha (fun r =>
    r * ((1 - r ^ 2) ^ 2 - 6 / 13 * (1 - r ^ 2) + 3 / 143) *
      selfNHNNB2 r) 14 c _ ?_ ?_
  · intro x
    norm_num [sum_range_succ, c, selfNHNNB2]
    ring
  · norm_num [sum_range_succ, c, selfWRMoment]
    ring

private theorem nh_nnb2_seven (a : 𝔼) (ha : ‖a‖ = 1) :
    let ν := (μ).map (fun ξ : 𝕊 => (⟪(ξ : 𝔼), a⟫ : ℝ))
    let r := fun t : ℝ => Real.sqrt (1 - t ^ 2)
    (∫ t, (r t) * ((1 - (r t) ^ 2) ^ 3 - 15 / 17 * (1 - (r t) ^ 2) ^ 2 +
        3 / 17 * (1 - (r t) ^ 2) - 1 / 221) * selfNHNNB2 (r t) ∂ν) =
      269604902289 / 51908706304000 * Real.pi := by
  intro ν r
  let c : ℕ → ℝ
    | 1 => 2781384 / 38675
    | 2 => -29304 / 2275
    | 3 => -466829749 / 966875
    | 4 => 179709 / 2275
    | 5 => 4507441879 / 3867500
    | 6 => -56721 / 325
    | 7 => -8654939299 / 7735000
    | 8 => 237429 / 1400
    | 9 => 431988257 / 6188000
    | 10 => -184593 / 2800
    | 11 => 2583278491 / 4760000
    | 12 => 1887 / 400
    | 13 => -17405449 / 70000
    | 15 => 16269 / 40000
    | _ => 0
  refine self_my_integral a ha (fun r =>
    r * ((1 - r ^ 2) ^ 3 - 15 / 17 * (1 - r ^ 2) ^ 2 +
        3 / 17 * (1 - r ^ 2) - 1 / 221) * selfNHNNB2 r) 16 c _ ?_ ?_
  · intro x
    norm_num [sum_range_succ, c, selfNHNNB2]
    ring
  · norm_num [sum_range_succ, c, selfWRMoment]
    ring

private theorem nh_nnb2_square (a : 𝔼) (ha : ‖a‖ = 1) :
    let ν := (μ).map (fun ξ : 𝕊 => (⟪(ξ : 𝔼), a⟫ : ℝ))
    let r := fun t : ℝ => Real.sqrt (1 - t ^ 2)
    (∫ t, selfNHNNB2 (r t) ^ 2 ∂ν) =
      299542225150069 / 437325000000 - 1949017637470923 / 82208358400000 * Real.pi := by
  intro ν r
  let c : ℕ → ℝ
    | 0 => 120876514929 / 1960000
    | 1 => -21649945383 / 980000
    | 2 => -22030864762101 / 98000000
    | 3 => 6703273922427 / 98000000
    | 4 => 3819360788824069 / 19600000000
    | 5 => -5083837385133 / 98000000
    | 6 => 2793236835087217 / 19600000000
    | 7 => -7715279242089 / 392000000
    | 8 => -3554779293285371 / 15680000000
    | 9 => 10945015840077 / 392000000
    | 10 => -32266596581567 / 3920000000
    | 11 => -133469319633 / 56000000
    | 12 => 481478202116413 / 7840000000
    | 13 => 30699603 / 8000000
    | 14 => -141094187751 / 700000000
    | 16 => 264680361 / 1600000000
    | _ => 0
  refine self_my_integral a ha (fun r =>
    selfNHNNB2 r ^ 2) 17 c _ ?_ ?_
  · intro x
    norm_num [sum_range_succ, c, selfNHNNB2]
    ring
  · norm_num [sum_range_succ, c, selfWRMoment]
    ring

/-- The monic projections and squared mass of NNB2. -/
theorem self_nh_raw_nnb2 (a : 𝔼) (ha : ‖a‖ = 1) :
    let ν := (μ).map (fun ξ : 𝕊 => (⟪(ξ : 𝔼), a⟫ : ℝ))
    selfNHRaw ν selfNHNNB2
      (1887 / 1540 + 7367702619 / 1835008000 * Real.pi)
      (-393754 / 525525 + 30557883929 / 88080384000 * Real.pi)
      (-10064 / 3578575 + 1256292064659 / 8396996608000 * Real.pi)
      (269604902289 / 51908706304000 * Real.pi)
      (299542225150069 / 437325000000 - 1949017637470923 / 82208358400000 * Real.pi) := by
  intro ν
  exact ⟨nh_nnb2_one a ha, nh_nnb2_three a ha, nh_nnb2_five a ha,
    nh_nnb2_seven a ha, nh_nnb2_square a ha⟩

end HarmonicMap
