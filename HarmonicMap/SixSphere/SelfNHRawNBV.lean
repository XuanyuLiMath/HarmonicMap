module

public import HarmonicMap.SixSphere.SelfMYIntegral
public import HarmonicMap.Defs.SelfNHProfiles
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Raw radial moments of NBV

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

private theorem nh_nbv_one (a : 𝔼) (ha : ‖a‖ = 1) :
    let ν := (μ).map (fun ξ : 𝕊 => (⟪(ξ : 𝔼), a⟫ : ℝ))
    let r := fun t : ℝ => Real.sqrt (1 - t ^ 2)
    (∫ t, (r t) * selfNHNBV (r t) ∂ν) =
      -432089 / 8800 + 862105257 / 52428800 * Real.pi := by
  intro ν r
  let c : ℕ → ℝ
    | 1 => -51243 / 400
    | 2 => 2121141 / 1600
    | 3 => 7241493 / 80000
    | 4 => -5392587 / 3200
    | 5 => -2169857 / 32000
    | 6 => 18207 / 128
    | 7 => 7001127 / 32000
    | 9 => 11781 / 16000
    | _ => 0
  refine self_my_integral a ha (fun r =>
    r * selfNHNBV r) 10 c _ ?_ ?_
  · intro x
    norm_num [sum_range_succ, c, selfNHNBV]
    ring
  · norm_num [sum_range_succ, c, selfWRMoment]
    ring

private theorem nh_nbv_three (a : 𝔼) (ha : ‖a‖ = 1) :
    let ν := (μ).map (fun ξ : 𝕊 => (⟪(ξ : 𝔼), a⟫ : ℝ))
    let r := fun t : ℝ => Real.sqrt (1 - t ^ 2)
    (∫ t, (r t) * ((1 - (r t) ^ 2) - 1 / 9) * selfNHNBV (r t) ∂ν) =
      20333377 / 900900 - 18351612121 / 8388608000 * Real.pi := by
  intro ν r
  let c : ℕ → ℝ
    | 1 => -17081 / 150
    | 2 => 707047 / 600
    | 3 => 391066 / 1875
    | 4 => -13553539 / 4800
    | 5 => -108570577 / 720000
    | 6 => 5797187 / 3200
    | 7 => 8393081 / 32000
    | 8 => -18207 / 128
    | 9 => -6980183 / 32000
    | 11 => -11781 / 16000
    | _ => 0
  refine self_my_integral a ha (fun r =>
    r * ((1 - r ^ 2) - 1 / 9) * selfNHNBV r) 12 c _ ?_ ?_
  · intro x
    norm_num [sum_range_succ, c, selfNHNBV]
    ring
  · norm_num [sum_range_succ, c, selfWRMoment]
    ring

private theorem nh_nbv_five (a : 𝔼) (ha : ‖a‖ = 1) :
    let ν := (μ).map (fun ξ : 𝕊 => (⟪(ξ : 𝔼), a⟫ : ℝ))
    let r := fun t : ℝ => Real.sqrt (1 - t ^ 2)
    (∫ t, (r t) * ((1 - (r t) ^ 2) ^ 2 - 6 / 13 * (1 - (r t) ^ 2) + 3 / 143) *
      selfNHNBV (r t) ∂ν) =
      1734 / 20449 + 15550749837 / 599785472000 * Real.pi := by
  intro ν r
  let c : ℕ → ℝ
    | 1 => -51243 / 715
    | 2 => 192831 / 260
    | 3 => 2725011 / 11000
    | 4 => -6823545 / 2288
    | 5 => -174632483 / 572000
    | 6 => 914714733 / 228800
    | 7 => 3629180249 / 11440000
    | 8 => -79207131 / 41600
    | 9 => -168059321 / 416000
    | 10 => 18207 / 128
    | 11 => 90543411 / 416000
    | 13 => 11781 / 16000
    | _ => 0
  refine self_my_integral a ha (fun r =>
    r * ((1 - r ^ 2) ^ 2 - 6 / 13 * (1 - r ^ 2) + 3 / 143) *
      selfNHNBV r) 14 c _ ?_ ?_
  · intro x
    norm_num [sum_range_succ, c, selfNHNBV]
    ring
  · norm_num [sum_range_succ, c, selfWRMoment]
    ring

private theorem nh_nbv_seven (a : 𝔼) (ha : ‖a‖ = 1) :
    let ν := (μ).map (fun ξ : 𝕊 => (⟪(ξ : 𝔼), a⟫ : ℝ))
    let r := fun t : ℝ => Real.sqrt (1 - t ^ 2)
    (∫ t, (r t) * ((1 - (r t) ^ 2) ^ 3 - 15 / 17 * (1 - (r t) ^ 2) ^ 2 +
        3 / 17 * (1 - (r t) ^ 2) - 1 / 221) * selfNHNBV (r t) ∂ν) =
      -4233525489 / 1140850688000 * Real.pi := by
  intro ν r
  let c : ℕ → ℝ
    | 1 => -204972 / 5525
    | 2 => 124773 / 325
    | 3 => 28601709 / 138125
    | 4 => -6134991 / 2600
    | 5 => -54432851 / 130000
    | 6 => 2718387 / 520
    | 7 => 1058328513 / 2210000
    | 8 => -8152239 / 1600
    | 9 => -9596211783 / 17680000
    | 10 => 6356487 / 3200
    | 11 => 16962509 / 32000
    | 12 => -18207 / 128
    | 13 => -6951231 / 32000
    | 15 => -11781 / 16000
    | _ => 0
  refine self_my_integral a ha (fun r =>
    r * ((1 - r ^ 2) ^ 3 - 15 / 17 * (1 - r ^ 2) ^ 2 +
        3 / 17 * (1 - r ^ 2) - 1 / 221) * selfNHNBV r) 16 c _ ?_ ?_
  · intro x
    norm_num [sum_range_succ, c, selfNHNBV]
    ring
  · norm_num [sum_range_succ, c, selfWRMoment]
    ring

private theorem nh_nbv_square (a : 𝔼) (ha : ‖a‖ = 1) :
    let ν := (μ).map (fun ξ : 𝕊 => (⟪(ξ : 𝔼), a⟫ : ℝ))
    let r := fun t : ℝ => Real.sqrt (1 - t ^ 2)
    (∫ t, selfNHNBV (r t) ^ 2 ∂ν) =
      640856324820064357 / 15215200000000 -
        111297867495154317 / 13421772800000 * Real.pi := by
  intro ν r
  let c : ℕ → ℝ
    | 0 => 2625845049 / 160000
    | 1 => -108693628263 / 320000
    | 2 => 110996675243829 / 64000000
    | 3 => 42993461267613 / 64000000
    | 4 => -28432464251297451 / 6400000000
    | 5 => -8341018843947 / 16000000
    | 6 => 1007569935489981 / 320000000
    | 7 => 42720356332383 / 51200000
    | 8 => -2229200852125111 / 5120000000
    | 9 => -483023680713 / 640000
    | 10 => -23819903871813 / 2560000000
    | 11 => 3059677847331 / 51200000
    | 12 => 48913526928861 / 1024000000
    | 13 => 214496667 / 1024000
    | 14 => 82480277187 / 256000000
    | 16 => 138791961 / 256000000
    | _ => 0
  refine self_my_integral a ha (fun r =>
    selfNHNBV r ^ 2) 17 c _ ?_ ?_
  · intro x
    norm_num [sum_range_succ, c, selfNHNBV]
    ring
  · norm_num [sum_range_succ, c, selfWRMoment]
    ring

/-- The monic projections and squared mass of NBV. -/
theorem self_nh_raw_nbv (a : 𝔼) (ha : ‖a‖ = 1) :
    let ν := (μ).map (fun ξ : 𝕊 => (⟪(ξ : 𝔼), a⟫ : ℝ))
    selfNHRaw ν selfNHNBV
      (-432089 / 8800 + 862105257 / 52428800 * Real.pi)
      (20333377 / 900900 - 18351612121 / 8388608000 * Real.pi)
      (1734 / 20449 + 15550749837 / 599785472000 * Real.pi)
      (-4233525489 / 1140850688000 * Real.pi)
      (640856324820064357 / 15215200000000 -
        111297867495154317 / 13421772800000 * Real.pi) := by
  intro ν
  exact ⟨nh_nbv_one a ha, nh_nbv_three a ha, nh_nbv_five a ha,
    nh_nbv_seven a ha, nh_nbv_square a ha⟩

end HarmonicMap
