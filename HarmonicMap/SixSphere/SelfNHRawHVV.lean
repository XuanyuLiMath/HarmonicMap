module

public import HarmonicMap.SixSphere.SelfMYIntegral
public import HarmonicMap.Defs.SelfNHProfiles
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Raw radial moments of HVV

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

private theorem nh_hvv_one (a : 𝔼) (ha : ‖a‖ = 1) :
    let ν := (μ).map (fun ξ : 𝕊 => (⟪(ξ : 𝔼), a⟫ : ℝ))
    let r := fun t : ℝ => Real.sqrt (1 - t ^ 2)
    (∫ t, (r t) * selfNHHVV (r t) ∂ν) =
      -3757 / 16 + 101210051 / 13107200 * Real.pi := by
  intro ν r
  let c : ℕ → ℝ
    | 1 => -148 / 5
    | 2 => -9537 / 32
    | 3 => 367427 / 4800
    | 4 => 867 / 32
    | 5 => -334883 / 24000
    | 7 => -187 / 4000
    | _ => 0
  refine self_my_integral a ha (fun r =>
    r * selfNHHVV r) 8 c _ ?_ ?_
  · intro x
    norm_num [sum_range_succ, c, selfNHHVV]
    ring
  · norm_num [sum_range_succ, c, selfWRMoment]
    ring

private theorem nh_hvv_three (a : 𝔼) (ha : ‖a‖ = 1) :
    let ν := (μ).map (fun ξ : 𝕊 => (⟪(ξ : 𝔼), a⟫ : ℝ))
    let r := fun t : ℝ => Real.sqrt (1 - t ^ 2)
    (∫ t, (r t) * ((1 - (r t) ^ 2) - 1 / 9) * selfNHHVV (r t) ∂ν) =
      -289 / 693 - 29332793 / 117964800 * Real.pi := by
  intro ν r
  let c : ℕ → ℝ
    | 1 => -1184 / 45
    | 2 => -3179 / 12
    | 3 => 527267 / 5400
    | 4 => 30923 / 96
    | 5 => -19213279 / 216000
    | 6 => -867 / 32
    | 7 => 1001657 / 72000
    | 9 => 187 / 4000
    | _ => 0
  refine self_my_integral a ha (fun r =>
    r * ((1 - r ^ 2) - 1 / 9) * selfNHHVV r) 10 c _ ?_ ?_
  · intro x
    norm_num [sum_range_succ, c, selfNHHVV]
    ring
  · norm_num [sum_range_succ, c, selfWRMoment]
    ring

private theorem nh_hvv_five (a : 𝔼) (ha : ‖a‖ = 1) :
    let ν := (μ).map (fun ξ : 𝕊 => (⟪(ξ : 𝔼), a⟫ : ℝ))
    let r := fun t : ℝ => Real.sqrt (1 - t ^ 2)
    (∫ t, (r t) * ((1 - (r t) ^ 2) ^ 2 - 6 / 13 * (1 - (r t) ^ 2) + 3 / 143) *
      selfNHHVV (r t) ∂ν) =
      -688117333 / 59978547200 * Real.pi := by
  intro ν r
  let c : ℕ → ℝ
    | 1 => -2368 / 143
    | 2 => -4335 / 26
    | 3 => 58319 / 660
    | 4 => 541875 / 1144
    | 5 => -26627377 / 171600
    | 6 => -141321 / 416
    | 7 => 6114451 / 62400
    | 8 => 867 / 32
    | 9 => -4331039 / 312000
    | 11 => -187 / 4000
    | _ => 0
  refine self_my_integral a ha (fun r =>
    r * ((1 - r ^ 2) ^ 2 - 6 / 13 * (1 - r ^ 2) + 3 / 143) *
      selfNHHVV r) 12 c _ ?_ ?_
  · intro x
    norm_num [sum_range_succ, c, selfNHHVV]
    ring
  · norm_num [sum_range_succ, c, selfWRMoment]
    ring

private theorem nh_hvv_seven (a : 𝔼) (ha : ‖a‖ = 1) :
    let ν := (μ).map (fun ξ : 𝕊 => (⟪(ξ : 𝔼), a⟫ : ℝ))
    let r := fun t : ℝ => Real.sqrt (1 - t ^ 2)
    (∫ t, (r t) * ((1 - (r t) ^ 2) ^ 3 - 15 / 17 * (1 - (r t) ^ 2) ^ 2 +
        3 / 17 * (1 - (r t) ^ 2) - 1 / 221) * selfNHHVV (r t) ∂ν) =
      -36510313 / 46347059200 * Real.pi := by
  intro ν r
  let c : ℕ → ℝ
    | 1 => -9472 / 1105
    | 2 => -1122 / 13
    | 3 => 1060067 / 16575
    | 4 => 22287 / 52
    | 5 => -115885729 / 663000
    | 6 => -5355 / 8
    | 7 => 93432439 / 442000
    | 8 => 11373 / 32
    | 9 => -508943 / 4800
    | 10 => -867 / 32
    | 11 => 332507 / 24000
    | 13 => 187 / 4000
    | _ => 0
  refine self_my_integral a ha (fun r =>
    r * ((1 - r ^ 2) ^ 3 - 15 / 17 * (1 - r ^ 2) ^ 2 +
        3 / 17 * (1 - r ^ 2) - 1 / 221) * selfNHHVV r) 14 c _ ?_ ?_
  · intro x
    norm_num [sum_range_succ, c, selfNHHVV]
    ring
  · norm_num [sum_range_succ, c, selfWRMoment]
    ring

private theorem nh_hvv_square (a : 𝔼) (ha : ‖a‖ = 1) :
    let ν := (μ).map (fun ξ : 𝕊 => (⟪(ξ : 𝔼), a⟫ : ℝ))
    let r := fun t : ℝ => Real.sqrt (1 - t ^ 2)
    (∫ t, selfNHHVV (r t) ^ 2 ∂ν) =
      14068385963743901 / 216216000000 - 110551914753 / 26214400 * Real.pi := by
  intro ν r
  let c : ℕ → ℝ
    | 0 => 21904 / 25
    | 1 => 352869 / 20
    | 2 => 32367754103 / 384000
    | 3 => -1209111553 / 25600
    | 4 => -43610276803 / 4608000
    | 5 => 99720317 / 8000
    | 6 => -80603136031 / 57600000
    | 7 => -93214349 / 128000
    | 8 => 108024092749 / 576000000
    | 9 => -162129 / 64000
    | 10 => 62623121 / 48000000
    | 12 => 34969 / 16000000
    | _ => 0
  refine self_my_integral a ha (fun r =>
    selfNHHVV r ^ 2) 13 c _ ?_ ?_
  · intro x
    norm_num [sum_range_succ, c, selfNHHVV]
    ring
  · norm_num [sum_range_succ, c, selfWRMoment]
    ring

/-- The monic projections and squared mass of HVV. -/
theorem self_nh_raw_hvv (a : 𝔼) (ha : ‖a‖ = 1) :
    let ν := (μ).map (fun ξ : 𝕊 => (⟪(ξ : 𝔼), a⟫ : ℝ))
    selfNHRaw ν selfNHHVV
      (-3757 / 16 + 101210051 / 13107200 * Real.pi)
      (-289 / 693 - 29332793 / 117964800 * Real.pi)
      (-688117333 / 59978547200 * Real.pi)
      (-36510313 / 46347059200 * Real.pi)
      (14068385963743901 / 216216000000 - 110551914753 / 26214400 * Real.pi) := by
  intro ν
  exact ⟨nh_hvv_one a ha, nh_hvv_three a ha, nh_hvv_five a ha,
    nh_hvv_seven a ha, nh_hvv_square a ha⟩

end HarmonicMap
