module

public import HarmonicMap.SixSphere.SelfMYIntegral
public import HarmonicMap.Defs.SelfNHProfiles
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Raw radial moments of HBB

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

private theorem nh_hbb_one (a : 𝔼) (ha : ‖a‖ = 1) :
    let ν := (μ).map (fun ξ : 𝕊 => (⟪(ξ : 𝔼), a⟫ : ℝ))
    let r := fun t : ℝ => Real.sqrt (1 - t ^ 2)
    (∫ t, (r t) * selfNHHBB (r t) ∂ν) =
      -501313 / 44000 + 39166715159 / 20971520000 * Real.pi := by
  intro ν r
  let c : ℕ → ℝ
    | 1 => -233823 / 16000
    | 2 => 851037 / 8000
    | 3 => 1991235611 / 4800000
    | 4 => -2334219 / 16000
    | 5 => -6623015773 / 9600000
    | 6 => 39627 / 3200
    | 7 => 6975467 / 25000
    | 9 => -113883 / 640000
    | _ => 0
  refine self_my_integral a ha (fun r =>
    r * selfNHHBB r) 10 c _ ?_ ?_
  · intro x
    norm_num [sum_range_succ, c, selfNHHBB]
    ring
  · norm_num [sum_range_succ, c, selfWRMoment]
    ring

private theorem nh_hbb_three (a : 𝔼) (ha : ‖a‖ = 1) :
    let ν := (μ).map (fun ξ : 𝕊 => (⟪(ξ : 𝔼), a⟫ : ℝ))
    let r := fun t : ℝ => Real.sqrt (1 - t ^ 2)
    (∫ t, (r t) * ((1 - (r t) ^ 2) - 1 / 9) * selfNHHBB (r t) ∂ν) =
      799459 / 409500 + 2537809953271 / 3019898880000 * Real.pi := by
  intro ν r
  let c : ℕ → ℝ
    | 1 => -77941 / 6000
    | 2 => 283679 / 3000
    | 3 => 4140301747 / 10800000
    | 4 => -5665403 / 24000
    | 5 => -44413183591 / 43200000
    | 6 => 2510339 / 16000
    | 7 => 27011925527 / 28800000
    | 8 => -39627 / 3200
    | 9 => -335012221 / 1200000
    | 11 => 113883 / 640000
    | _ => 0
  refine self_my_integral a ha (fun r =>
    r * ((1 - r ^ 2) - 1 / 9) * selfNHHBB r) 12 c _ ?_ ?_
  · intro x
    norm_num [sum_range_succ, c, selfNHHBB]
    ring
  · norm_num [sum_range_succ, c, selfWRMoment]
    ring

private theorem nh_hbb_five (a : 𝔼) (ha : ‖a‖ = 1) :
    let ν := (μ).map (fun ξ : 𝕊 => (⟪(ξ : 𝔼), a⟫ : ℝ))
    let r := fun t : ℝ => Real.sqrt (1 - t ^ 2)
    (∫ t, (r t) * ((1 - (r t) ^ 2) ^ 2 - 6 / 13 * (1 - (r t) ^ 2) + 3 / 143) *
      selfNHHBB (r t) ∂ν) =
      3774 / 511225 + 10651017037 / 8724152320000 * Real.pi := by
  intro ν r
  let c : ℕ → ℝ
    | 1 => -233823 / 28600
    | 2 => 77367 / 1300
    | 3 => 1092069793 / 4290000
    | 4 => -2805969 / 11440
    | 5 => -540169297 / 520000
    | 6 => 29722137 / 88000
    | 7 => 373473866841 / 228800000
    | 8 => -34307547 / 208000
    | 9 => -139683215209 / 124800000
    | 10 => 39627 / 3200
    | 11 => 2904641347 / 10400000
    | 13 => -113883 / 640000
    | _ => 0
  refine self_my_integral a ha (fun r =>
    r * ((1 - r ^ 2) ^ 2 - 6 / 13 * (1 - r ^ 2) + 3 / 143) *
      selfNHHBB r) 14 c _ ?_ ?_
  · intro x
    norm_num [sum_range_succ, c, selfNHHBB]
    ring
  · norm_num [sum_range_succ, c, selfWRMoment]
    ring

private theorem nh_hbb_seven (a : 𝔼) (ha : ‖a‖ = 1) :
    let ν := (μ).map (fun ξ : 𝕊 => (⟪(ξ : 𝔼), a⟫ : ℝ))
    let r := fun t : ℝ => Real.sqrt (1 - t ^ 2)
    (∫ t, (r t) * ((1 - (r t) ^ 2) ^ 3 - 15 / 17 * (1 - (r t) ^ 2) ^ 2 +
        3 / 17 * (1 - (r t) ^ 2) - 1 / 221) * selfNHHBB (r t) ∂ν) =
      -134905154999 / 45634027520000 * Real.pi := by
  intro ν r
  let c : ℕ → ℝ
    | 1 => -233823 / 55250
    | 2 => 50061 / 1625
    | 3 => 4666403497 / 33150000
    | 4 => -2501607 / 13000
    | 5 => -108253845571 / 132600000
    | 6 => 226107 / 520
    | 7 => 172192144161 / 88400000
    | 8 => -3462423 / 8000
    | 9 => -2407761799921 / 1060800000
    | 10 => 2753799 / 16000
    | 11 => 209061121829 / 163200000
    | 12 => -39627 / 3200
    | 13 => -223516399 / 800000
    | 15 => 113883 / 640000
    | _ => 0
  refine self_my_integral a ha (fun r =>
    r * ((1 - r ^ 2) ^ 3 - 15 / 17 * (1 - r ^ 2) ^ 2 +
        3 / 17 * (1 - r ^ 2) - 1 / 221) * selfNHHBB r) 16 c _ ?_ ?_
  · intro x
    norm_num [sum_range_succ, c, selfNHHBB]
    ring
  · norm_num [sum_range_succ, c, selfWRMoment]
    ring

private theorem nh_hbb_square (a : 𝔼) (ha : ‖a‖ = 1) :
    let ν := (μ).map (fun ξ : 𝕊 => (⟪(ξ : 𝔼), a⟫ : ℝ))
    let r := fun t : ℝ => Real.sqrt (1 - t ^ 2)
    (∫ t, selfNHHBB (r t) ^ 2 ∂ν) =
      7579187527717070971 / 8465184000000000 +
        175619773439163717 / 1073741824000000 * Real.pi := by
  intro ν r
  let c : ℕ → ℝ
    | 0 => 54673195329 / 256000000
    | 1 => -198992024451 / 64000000
    | 2 => -10346099683151 / 12800000000
    | 3 => 592161431354719 / 6400000000
    | 4 => 3714460859004517021 / 23040000000000
    | 5 => -343277000903697 / 1280000000
    | 6 => -12824803567320885503 / 23040000000000
    | 7 => 6935925473777843 / 25600000000
    | 8 => 64866554274252947161 / 92160000000000
    | 9 => -2522516516669439 / 25600000000
    | 10 => -2956668304841310989 / 7680000000000
    | 11 => 35647182205929 / 5120000000
    | 12 => 399856371308179353 / 5120000000000
    | 13 => -4512841641 / 1024000000
    | 14 => -794387108361 / 8000000000
    | 16 => 12969337689 / 409600000000
    | _ => 0
  refine self_my_integral a ha (fun r =>
    selfNHHBB r ^ 2) 17 c _ ?_ ?_
  · intro x
    norm_num [sum_range_succ, c, selfNHHBB]
    ring
  · norm_num [sum_range_succ, c, selfWRMoment]
    ring

/-- The monic projections and squared mass of HBB. -/
theorem self_nh_raw_hbb (a : 𝔼) (ha : ‖a‖ = 1) :
    let ν := (μ).map (fun ξ : 𝕊 => (⟪(ξ : 𝔼), a⟫ : ℝ))
    selfNHRaw ν selfNHHBB
      (-501313 / 44000 + 39166715159 / 20971520000 * Real.pi)
      (799459 / 409500 + 2537809953271 / 3019898880000 * Real.pi)
      (3774 / 511225 + 10651017037 / 8724152320000 * Real.pi)
      (-134905154999 / 45634027520000 * Real.pi)
      (7579187527717070971 / 8465184000000000 +
        175619773439163717 / 1073741824000000 * Real.pi) := by
  intro ν
  exact ⟨nh_hbb_one a ha, nh_hbb_three a ha, nh_hbb_five a ha,
    nh_hbb_seven a ha, nh_hbb_square a ha⟩

end HarmonicMap
