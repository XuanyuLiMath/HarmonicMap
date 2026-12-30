module

public import HarmonicMap.SixSphere.SelfMYIntegral
public import HarmonicMap.Defs.SelfNHProfiles
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Raw radial moments of HYV0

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

private theorem nh_hyv0_one (a : 𝔼) (ha : ‖a‖ = 1) :
    let ν := (μ).map (fun ξ : 𝕊 => (⟪(ξ : 𝔼), a⟫ : ℝ))
    let r := fun t : ℝ => Real.sqrt (1 - t ^ 2)
    (∫ t, (r t) * selfNHHYV0 (r t) ∂ν) =
      4110153 / 6553600 * Real.pi := by
  intro ν r
  let c : ℕ → ℝ
    | 1 => 1272 / 5
    | 3 => -170173 / 800
    | 5 => -334883 / 4000
    | 7 => -561 / 2000
    | _ => 0
  refine self_my_integral a ha (fun r =>
    r * selfNHHYV0 r) 8 c _ ?_ ?_
  · intro x
    norm_num [sum_range_succ, c, selfNHHYV0]
    ring
  · norm_num [sum_range_succ, c, selfWRMoment]
    ring

private theorem nh_hyv0_three (a : 𝔼) (ha : ‖a‖ = 1) :
    let ν := (μ).map (fun ξ : 𝕊 => (⟪(ξ : 𝔼), a⟫ : ℝ))
    let r := fun t : ℝ => Real.sqrt (1 - t ^ 2)
    (∫ t, (r t) * ((1 - (r t) ^ 2) - 1 / 9) * selfNHHYV0 (r t) ∂ν) =
      42859207 / 19660800 * Real.pi := by
  intro ν r
  let c : ℕ → ℝ
    | 1 => 3392 / 15
    | 3 => -399133 / 900
    | 5 => 4978721 / 36000
    | 7 => 1001657 / 12000
    | 9 => 561 / 2000
    | _ => 0
  refine self_my_integral a ha (fun r =>
    r * ((1 - r ^ 2) - 1 / 9) * selfNHHYV0 r) 10 c _ ?_ ?_
  · intro x
    norm_num [sum_range_succ, c, selfNHHYV0]
    ring
  · norm_num [sum_range_succ, c, selfWRMoment]
    ring

private theorem nh_hyv0_five (a : 𝔼) (ha : ‖a‖ = 1) :
    let ν := (μ).map (fun ξ : 𝕊 => (⟪(ξ : 𝔼), a⟫ : ℝ))
    let r := fun t : ℝ => Real.sqrt (1 - t ^ 2)
    (∫ t, (r t) * ((1 - (r t) ^ 2) ^ 2 - 6 / 13 * (1 - (r t) ^ 2) + 3 / 143) *
      selfNHHYV0 (r t) ∂ν) =
      1824800001 / 29989273600 * Real.pi := by
  intro ν r
  let c : ℕ → ℝ
    | 1 => 20352 / 143
    | 3 => -729853 / 1430
    | 5 => 15295823 / 28600
    | 7 => -874349 / 10400
    | 9 => -4331039 / 52000
    | 11 => -561 / 2000
    | _ => 0
  refine self_my_integral a ha (fun r =>
    r * ((1 - r ^ 2) ^ 2 - 6 / 13 * (1 - r ^ 2) + 3 / 143) *
      selfNHHYV0 r) 12 c _ ?_ ?_
  · intro x
    norm_num [sum_range_succ, c, selfNHHYV0]
    ring
  · norm_num [sum_range_succ, c, selfWRMoment]
    ring

private theorem nh_hyv0_seven (a : 𝔼) (ha : ‖a‖ = 1) :
    let ν := (μ).map (fun ξ : 𝕊 => (⟪(ξ : 𝔼), a⟫ : ℝ))
    let r := fun t : ℝ => Real.sqrt (1 - t ^ 2)
    (∫ t, (r t) * ((1 - (r t) ^ 2) ^ 3 - 15 / 17 * (1 - (r t) ^ 2) ^ 2 +
        3 / 17 * (1 - (r t) ^ 2) - 1 / 221) * selfNHHYV0 (r t) ∂ν) =
      130085061 / 23173529600 * Real.pi := by
  intro ν r
  let c : ℕ → ℝ
    | 1 => 81408 / 1105
    | 3 => -2324666 / 5525
    | 5 => 90034271 / 110500
    | 7 => -129670683 / 221000
    | 9 => 28657 / 800
    | 11 => 332507 / 4000
    | 13 => 561 / 2000
    | _ => 0
  refine self_my_integral a ha (fun r =>
    r * ((1 - r ^ 2) ^ 3 - 15 / 17 * (1 - r ^ 2) ^ 2 +
        3 / 17 * (1 - r ^ 2) - 1 / 221) * selfNHHYV0 r) 14 c _ ?_ ?_
  · intro x
    norm_num [sum_range_succ, c, selfNHHYV0]
    ring
  · norm_num [sum_range_succ, c, selfWRMoment]
    ring

private theorem nh_hyv0_square (a : 𝔼) (ha : ‖a‖ = 1) :
    let ν := (μ).map (fun ξ : 𝕊 => (⟪(ξ : 𝔼), a⟫ : ℝ))
    let r := fun t : ℝ => Real.sqrt (1 - t ^ 2)
    (∫ t, selfNHHYV0 (r t) ^ 2 ∂ν) =
      1341778185109 / 429000000 := by
  intro ν r
  let c : ℕ → ℝ
    | 0 => 1617984 / 25
    | 2 => -27057507 / 250
    | 4 => 339338933 / 128000
    | 6 => 56759695319 / 1600000
    | 8 => 114055964749 / 16000000
    | 10 => 187869363 / 4000000
    | 12 => 314721 / 4000000
    | _ => 0
  refine self_my_integral a ha (fun r =>
    selfNHHYV0 r ^ 2) 13 c _ ?_ ?_
  · intro x
    norm_num [sum_range_succ, c, selfNHHYV0]
    ring
  · norm_num [sum_range_succ, c, selfWRMoment]

/-- The monic projections and squared mass of HYV0. -/
theorem self_nh_raw_hyv0 (a : 𝔼) (ha : ‖a‖ = 1) :
    let ν := (μ).map (fun ξ : 𝕊 => (⟪(ξ : 𝔼), a⟫ : ℝ))
    selfNHRaw ν selfNHHYV0
      (4110153 / 6553600 * Real.pi)
      (42859207 / 19660800 * Real.pi)
      (1824800001 / 29989273600 * Real.pi)
      (130085061 / 23173529600 * Real.pi)
      (1341778185109 / 429000000) := by
  intro ν
  exact ⟨nh_hyv0_one a ha, nh_hyv0_three a ha, nh_hyv0_five a ha,
    nh_hyv0_seven a ha, nh_hyv0_square a ha⟩

end HarmonicMap
