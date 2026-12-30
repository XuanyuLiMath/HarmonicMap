module

public import HarmonicMap.SixSphere.SelfMYIntegral
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Raw radial moments of DV

III.7B.2 of `main.tex`. Use the three monic coordinates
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

private theorem my_dv_zero (a : 𝔼) (ha : ‖a‖ = 1) :
    let ν := (μ).map (fun ξ : 𝕊 => (⟪(ξ : 𝔼), a⟫ : ℝ))
    let r := fun t : ℝ => Real.sqrt (1 - t ^ 2)
    (∫ t, selfMYDV (r t) ∂ν) =
      640634479 / 2100000 - 129501951619629789 / 167772160000000 * Real.pi := by
  intro ν r
  let c : ℕ → ℝ
    | 0 => -76956 / 125
    | 1 => -279159759 / 100000
    | 2 => 41115363 / 40000
    | 3 => 201358863 / 1024000
    | 4 => 10381373 / 200000
    | 5 => -15216773661 / 640000000
    | 6 => 17391 / 100000
    | 7 => 15117358851 / 3200000000
    | 9 => 607211253 / 3200000000
    | 11 => 944163 / 1600000000
    | _ => 0
  refine self_my_integral a ha (fun r =>
    selfMYDV r) 12 c _ ?_ ?_
  · intro x
    norm_num [sum_range_succ, c, selfMYDV]
    ring
  · norm_num [sum_range_succ, c, selfWRMoment]
    ring

private theorem my_dv_two (a : 𝔼) (ha : ‖a‖ = 1) :
    let ν := (μ).map (fun ξ : 𝕊 => (⟪(ξ : 𝔼), a⟫ : ℝ))
    let r := fun t : ℝ => Real.sqrt (1 - t ^ 2)
    (∫ t, (1 - (r t) ^ 2 - 1 / 7) * selfMYDV (r t) ∂ν) =
      -31565157809 / 1051050000 + 7455289087606257 / 587202560000000 * Real.pi := by
  intro ν r
  let c : ℕ → ℝ
    | 0 => -461736 / 875
    | 1 => -837479277 / 350000
    | 2 => 209536809 / 140000
    | 3 => 265229058789 / 89600000
    | 4 => -1376749467 / 1400000
    | 5 => -972245667591 / 4480000000
    | 6 => -72460919 / 1400000
    | 7 => 89041604463 / 3200000000
    | 8 => -17391 / 100000
    | 9 => -102178244439 / 22400000000
    | 11 => -847829763 / 4480000000
    | 13 => -944163 / 1600000000
    | _ => 0
  refine self_my_integral a ha (fun r =>
    (1 - r ^ 2 - 1 / 7) * selfMYDV r) 14 c _ ?_ ?_
  · intro x
    norm_num [sum_range_succ, c, selfMYDV]
    ring
  · norm_num [sum_range_succ, c, selfWRMoment]
    ring

private theorem my_dv_four (a : 𝔼) (ha : ‖a‖ = 1) :
    let ν := (μ).map (fun ξ : 𝕊 => (⟪(ξ : 𝔼), a⟫ : ℝ))
    let r := fun t : ℝ => Real.sqrt (1 - t ^ 2)
    (∫ t, ((1 - (r t) ^ 2) ^ 2 - 6 / 11 * (1 - (r t) ^ 2) + 1 / 33) * selfMYDV (r t) ∂ν) =
      2985982 / 44240625 + 4991939242330329 / 14763950080000000 * Real.pi := by
  intro ν r
  let c : ℕ → ℝ
    | 0 => -37312 / 125
    | 1 => -93053253 / 68750
    | 2 => 38331041 / 27500
    | 3 => 73142888829 / 17600000
    | 4 => -215075968 / 103125
    | 5 => -61782931221 / 20000000
    | 6 => 2095428501 / 2200000
    | 7 => 8219678722377 / 35200000000
    | 8 => 10330781 / 200000
    | 9 => -215112366591 / 7040000000
    | 10 => 17391 / 100000
    | 11 => 2847011607 / 640000000
    | 13 => 604464597 / 3200000000
    | 15 => 944163 / 1600000000
    | _ => 0
  refine self_my_integral a ha (fun r =>
    ((1 - r ^ 2) ^ 2 - 6 / 11 * (1 - r ^ 2) + 1 / 33) * selfMYDV r) 16 c _ ?_ ?_
  · intro x
    norm_num [sum_range_succ, c, selfMYDV]
    ring
  · norm_num [sum_range_succ, c, selfWRMoment]
    ring

private theorem my_dv_square (a : 𝔼) (ha : ‖a‖ = 1) :
    let ν := (μ).map (fun ξ : 𝕊 => (⟪(ξ : 𝔼), a⟫ : ℝ))
    let r := fun t : ℝ => Real.sqrt (1 - t ^ 2)
    (∫ t, selfMYDV (r t) ^ 2 ∂ν) =
      326588405771172548165609188023 / 53838400000000000000000 -
        13393391166105088529212263 / 26843545600000000000 * Real.pi := by
  intro ν r
  let c : ℕ → ℝ
    | 0 => 5922225936 / 15625
    | 1 => 5370754603401 / 1562500
    | 2 => 65273875544826081 / 10000000000
    | 3 => -5980998860967321 / 1000000000
    | 4 => -5388484300345857 / 51200000000
    | 5 => 367909487654920857 / 2560000000000
    | 6 => 4553255460716297121513 / 16384000000000000
    | 7 => -28201857762671487 / 800000000000
    | 8 => -1338361124729242783079 / 40960000000000000
    | 9 => 9060176955445497 / 1280000000000
    | 10 => 566005862726545077051 / 409600000000000000
    | 11 => 69722159624636877 / 80000000000000
    | 12 => -39240769593871066059 / 256000000000000000
    | 13 => 7217694527507541 / 320000000000000
    | 14 => 138513021468859330371 / 10240000000000000000
    | 15 => 10180859588361 / 80000000000000
    | 16 => 9035759263265442873 / 5120000000000000000
    | 17 => 16419938733 / 80000000000000
    | 18 => 425798509309176861 / 10240000000000000000
    | 20 => 573306398266239 / 2560000000000000000
    | 22 => 891443770569 / 2560000000000000000
    | _ => 0
  refine self_my_integral a ha (fun r =>
    selfMYDV r ^ 2) 23 c _ ?_ ?_
  · intro x
    norm_num [sum_range_succ, c, selfMYDV]
    ring
  · norm_num [sum_range_succ, c, selfWRMoment]
    ring

/-- Three signed monic projections and full squared mass of DV. -/
theorem self_my_raw_dv (a : 𝔼) (ha : ‖a‖ = 1) :
    let ν := (μ).map (fun ξ : 𝕊 => (⟪(ξ : 𝔼), a⟫ : ℝ))
    selfMYRaw ν selfMYDV
      (640634479 / 2100000 - 129501951619629789 / 167772160000000 * Real.pi)
      (-31565157809 / 1051050000 + 7455289087606257 / 587202560000000 * Real.pi)
      (2985982 / 44240625 + 4991939242330329 / 14763950080000000 * Real.pi)
      (326588405771172548165609188023 / 53838400000000000000000 -
        13393391166105088529212263 / 26843545600000000000 * Real.pi) := by
  intro ν
  exact ⟨my_dv_zero a ha, my_dv_two a ha,
    my_dv_four a ha, my_dv_square a ha⟩

end HarmonicMap
