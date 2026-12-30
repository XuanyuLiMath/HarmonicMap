module

public import HarmonicMap.SixSphere.SelfMYIntegral
public import HarmonicMap.Defs.SelfNHProfiles
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Raw radial moments of HYB0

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

private theorem nh_hyb0_one (a : 𝔼) (ha : ‖a‖ = 1) :
    let ν := (μ).map (fun ξ : 𝕊 => (⟪(ξ : 𝔼), a⟫ : ℝ))
    let r := fun t : ℝ => Real.sqrt (1 - t ^ 2)
    (∫ t, (r t) * selfNHHYB0 (r t) ∂ν) =
      -757477887 / 131072000 * Real.pi := by
  intro ν r
  let c : ℕ → ℝ
    | 1 => 188091 / 400
    | 3 => -15447479 / 40000
    | 5 => -3868787 / 20000
    | 7 => 16269 / 40000
    | _ => 0
  refine self_my_integral a ha (fun r =>
    r * selfNHHYB0 r) 8 c _ ?_ ?_
  · intro x
    norm_num [sum_range_succ, c, selfNHHYB0]
    ring
  · norm_num [sum_range_succ, c, selfWRMoment]
    ring

private theorem nh_hyb0_three (a : 𝔼) (ha : ‖a‖ = 1) :
    let ν := (μ).map (fun ξ : 𝕊 => (⟪(ξ : 𝔼), a⟫ : ℝ))
    let r := fun t : ℝ => Real.sqrt (1 - t ^ 2)
    (∫ t, (r t) * ((1 - (r t) ^ 2) - 1 / 9) * selfNHHYB0 (r t) ∂ν) =
      3342036763 / 786432000 * Real.pi := by
  intro ν r
  let c : ℕ → ℝ
    | 1 => 20899 / 50
    | 3 => -73215433 / 90000
    | 5 => 77126719 / 360000
    | 7 => 11628053 / 60000
    | 9 => -16269 / 40000
    | _ => 0
  refine self_my_integral a ha (fun r =>
    r * ((1 - r ^ 2) - 1 / 9) * selfNHHYB0 r) 10 c _ ?_ ?_
  · intro x
    norm_num [sum_range_succ, c, selfNHHYB0]
    ring
  · norm_num [sum_range_succ, c, selfWRMoment]
    ring

private theorem nh_hyb0_five (a : 𝔼) (ha : ‖a‖ = 1) :
    let ν := (μ).map (fun ξ : 𝕊 => (⟪(ξ : 𝔼), a⟫ : ℝ))
    let r := fun t : ℝ => Real.sqrt (1 - t ^ 2)
    (∫ t, (r t) * ((1 - (r t) ^ 2) ^ 2 - 6 / 13 * (1 - (r t) ^ 2) + 3 / 143) *
      selfNHHYB0 (r t) ∂ν) =
      5033041383 / 46137344000 * Real.pi := by
  intro ν r
  let c : ℕ → ℝ
    | 1 => 188091 / 715
    | 3 => -16793126 / 17875
    | 5 => 136728519 / 143000
    | 7 => -45947427 / 520000
    | 9 => -50456921 / 260000
    | 11 => 16269 / 40000
    | _ => 0
  refine self_my_integral a ha (fun r =>
    r * ((1 - r ^ 2) ^ 2 - 6 / 13 * (1 - r ^ 2) + 3 / 143) *
      selfNHHYB0 r) 12 c _ ?_ ?_
  · intro x
    norm_num [sum_range_succ, c, selfNHHYB0]
    ring
  · norm_num [sum_range_succ, c, selfWRMoment]
    ring

private theorem nh_hyb0_seven (a : 𝔼) (ha : ‖a‖ = 1) :
    let ν := (μ).map (fun ξ : 𝕊 => (⟪(ξ : 𝔼), a⟫ : ℝ))
    let r := fun t : ℝ => Real.sqrt (1 - t ^ 2)
    (∫ t, (r t) * ((1 - (r t) ^ 2) ^ 3 - 15 / 17 * (1 - (r t) ^ 2) ^ 2 +
        3 / 17 * (1 - (r t) ^ 2) - 1 / 221) * selfNHHYB0 (r t) ∂ν) =
      19119180603 / 1853882368000 * Real.pi := by
  intro ν r
  let c : ℕ → ℝ
    | 1 => 752364 / 5525
    | 3 => -214283683 / 276250
    | 5 => 126221803 / 85000
    | 7 => -1121383371 / 1105000
    | 9 => -16335977 / 680000
    | 11 => 3886013 / 20000
    | 13 => -16269 / 40000
    | _ => 0
  refine self_my_integral a ha (fun r =>
    r * ((1 - r ^ 2) ^ 3 - 15 / 17 * (1 - r ^ 2) ^ 2 +
        3 / 17 * (1 - r ^ 2) - 1 / 221) * selfNHHYB0 r) 14 c _ ?_ ?_
  · intro x
    norm_num [sum_range_succ, c, selfNHHYB0]
    ring
  · norm_num [sum_range_succ, c, selfWRMoment]
    ring

private theorem nh_hyb0_square (a : 𝔼) (ha : ‖a‖ = 1) :
    let ν := (μ).map (fun ξ : 𝕊 => (⟪(ξ : 𝔼), a⟫ : ℝ))
    let r := fun t : ℝ => Real.sqrt (1 - t ^ 2)
    (∫ t, selfNHHYB0 (r t) ^ 2 ∂ν) =
      34924364756079 / 2860000000 := by
  intro ν r
  let c : ℕ → ℝ
    | 0 => 35378224281 / 160000
    | 2 => -2905531772589 / 8000000
    | 4 => -52448998791359 / 1600000000
    | 6 => 59916008561923 / 400000000
    | 8 => 29683710666887 / 800000000
    | 10 => -62941295703 / 400000000
    | 12 => 264680361 / 1600000000
    | _ => 0
  refine self_my_integral a ha (fun r =>
    selfNHHYB0 r ^ 2) 13 c _ ?_ ?_
  · intro x
    norm_num [sum_range_succ, c, selfNHHYB0]
    ring
  · norm_num [sum_range_succ, c, selfWRMoment]

/-- The monic projections and squared mass of HYB0. -/
theorem self_nh_raw_hyb0 (a : 𝔼) (ha : ‖a‖ = 1) :
    let ν := (μ).map (fun ξ : 𝕊 => (⟪(ξ : 𝔼), a⟫ : ℝ))
    selfNHRaw ν selfNHHYB0
      (-757477887 / 131072000 * Real.pi)
      (3342036763 / 786432000 * Real.pi)
      (5033041383 / 46137344000 * Real.pi)
      (19119180603 / 1853882368000 * Real.pi)
      (34924364756079 / 2860000000) := by
  intro ν
  exact ⟨nh_hyb0_one a ha, nh_hyb0_three a ha, nh_hyb0_five a ha,
    nh_hyb0_seven a ha, nh_hyb0_square a ha⟩

end HarmonicMap
