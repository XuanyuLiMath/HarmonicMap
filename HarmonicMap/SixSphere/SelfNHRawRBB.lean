module

public import HarmonicMap.SixSphere.SelfMYIntegral
public import HarmonicMap.Defs.SelfNHProfiles
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Raw radial moments of RBB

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

private theorem nh_rbb_one (a : 𝔼) (ha : ‖a‖ = 1) :
    let ν := (μ).map (fun ξ : 𝕊 => (⟪(ξ : 𝔼), a⟫ : ℝ))
    let r := fun t : ℝ => Real.sqrt (1 - t ^ 2)
    (∫ t, (r t) * selfNHRBB (r t) ∂ν) =
      164553585477 / 10485760000 * Real.pi := by
  intro ν r
  let c : ℕ → ℝ
    | 1 => 5842131 / 8000
    | 3 => -1511504389 / 800000
    | 5 => 1331904227 / 1600000
    | 7 => 5570151 / 12500
    | 9 => -341649 / 320000
    | _ => 0
  refine self_my_integral a ha (fun r =>
    r * selfNHRBB r) 10 c _ ?_ ?_
  · intro x
    norm_num [sum_range_succ, c, selfNHRBB]
    ring
  · norm_num [sum_range_succ, c, selfWRMoment]
    ring

private theorem nh_rbb_three (a : 𝔼) (ha : ‖a‖ = 1) :
    let ν := (μ).map (fun ξ : 𝕊 => (⟪(ξ : 𝔼), a⟫ : ℝ))
    let r := fun t : ℝ => Real.sqrt (1 - t ^ 2)
    (∫ t, (r t) * ((1 - (r t) ^ 2) - 1 / 9) * selfNHRBB (r t) ∂ν) =
      -358053086729 / 503316480000 * Real.pi := by
  intro ν r
  let c : ℕ → ℝ
    | 1 => 1947377 / 3000
    | 3 => -4337488253 / 1800000
    | 5 => 18931156409 / 7200000
    | 7 => -2094434473 / 4800000
    | 9 => -89312221 / 200000
    | 11 => 341649 / 320000
    | _ => 0
  refine self_my_integral a ha (fun r =>
    r * ((1 - r ^ 2) - 1 / 9) * selfNHRBB r) 12 c _ ?_ ?_
  · intro x
    norm_num [sum_range_succ, c, selfNHRBB]
    ring
  · norm_num [sum_range_succ, c, selfWRMoment]
    ring

private theorem nh_rbb_five (a : 𝔼) (ha : ‖a‖ = 1) :
    let ν := (μ).map (fun ξ : 𝕊 => (⟪(ξ : 𝔼), a⟫ : ℝ))
    let r := fun t : ℝ => Real.sqrt (1 - t ^ 2)
    (∫ t, (r t) * ((1 - (r t) ^ 2) ^ 2 - 6 / 13 * (1 - (r t) ^ 2) + 3 / 143) *
      selfNHRBB (r t) ∂ν) =
      1686029074017 / 3690987520000 * Real.pi := by
  intro ν r
  let c : ℕ → ℝ
    | 1 => 5842131 / 14300
    | 3 => -1559045207 / 715000
    | 5 => 11733740199 / 2860000
    | 7 => -334135419477 / 114400000
    | 9 => 3042744791 / 20800000
    | 11 => 2325724041 / 5200000
    | 13 => -341649 / 320000
    | _ => 0
  refine self_my_integral a ha (fun r =>
    r * ((1 - r ^ 2) ^ 2 - 6 / 13 * (1 - r ^ 2) + 3 / 143) *
      selfNHRBB r) 14 c _ ?_ ?_
  · intro x
    norm_num [sum_range_succ, c, selfNHRBB]
    ring
  · norm_num [sum_range_succ, c, selfWRMoment]
    ring

private theorem nh_rbb_seven (a : 𝔼) (ha : ‖a‖ = 1) :
    let ν := (μ).map (fun ξ : 𝕊 => (⟪(ξ : 𝔼), a⟫ : ℝ))
    let r := fun t : ℝ => Real.sqrt (1 - t ^ 2)
    (∫ t, (r t) * ((1 - (r t) ^ 2) ^ 3 - 15 / 17 * (1 - (r t) ^ 2) ^ 2 +
        3 / 17 * (1 - (r t) ^ 2) - 1 / 221) * selfNHRBB (r t) ∂ν) =
      5469846795039 / 296621178880000 * Real.pi := by
  intro ν r
  let c : ℕ → ℝ
    | 1 => 5842131 / 27625
    | 3 => -8719086503 / 5525000
    | 5 => 98452754429 / 22100000
    | 7 => -255364217517 / 44200000
    | 9 => 534428620079 / 176800000
    | 11 => 3065881829 / 27200000
    | 13 => -179149197 / 400000
    | 15 => 341649 / 320000
    | _ => 0
  refine self_my_integral a ha (fun r =>
    r * ((1 - r ^ 2) ^ 3 - 15 / 17 * (1 - r ^ 2) ^ 2 +
        3 / 17 * (1 - r ^ 2) - 1 / 221) * selfNHRBB r) 16 c _ ?_ ?_
  · intro x
    norm_num [sum_range_succ, c, selfNHRBB]
    ring
  · norm_num [sum_range_succ, c, selfWRMoment]
    ring

private theorem nh_rbb_square (a : 𝔼) (ha : ‖a‖ = 1) :
    let ν := (μ).map (fun ξ : 𝕊 => (⟪(ξ : 𝔼), a⟫ : ℝ))
    let r := fun t : ℝ => Real.sqrt (1 - t ^ 2)
    (∫ t, selfNHRBB (r t) ^ 2 ∂ν) =
      122471965796998767 / 18088000000000 := by
  intro ν r
  let c : ℕ → ℝ
    | 0 => 34130494621161 / 64000000
    | 2 => -8830406647612959 / 3200000000
    | 4 => 3062761415325037021 / 640000000000
    | 6 => -1596647221391355503 / 640000000000
    | 8 => -2540708580680652839 / 2560000000000
    | 10 => 477392110178397033 / 640000000000
    | 12 => 251894542341414177 / 1280000000000
    | 14 => -1903036518999 / 2000000000
    | 16 => 116724039201 / 102400000000
    | _ => 0
  refine self_my_integral a ha (fun r =>
    selfNHRBB r ^ 2) 17 c _ ?_ ?_
  · intro x
    norm_num [sum_range_succ, c, selfNHRBB]
    ring
  · norm_num [sum_range_succ, c, selfWRMoment]

/-- The monic projections and squared mass of RBB. -/
theorem self_nh_raw_rbb (a : 𝔼) (ha : ‖a‖ = 1) :
    let ν := (μ).map (fun ξ : 𝕊 => (⟪(ξ : 𝔼), a⟫ : ℝ))
    selfNHRaw ν selfNHRBB
      (164553585477 / 10485760000 * Real.pi)
      (-358053086729 / 503316480000 * Real.pi)
      (1686029074017 / 3690987520000 * Real.pi)
      (5469846795039 / 296621178880000 * Real.pi)
      (122471965796998767 / 18088000000000) := by
  intro ν
  exact ⟨nh_rbb_one a ha, nh_rbb_three a ha, nh_rbb_five a ha,
    nh_rbb_seven a ha, nh_rbb_square a ha⟩

end HarmonicMap
