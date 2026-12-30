module

public import HarmonicMap.SixSphere.SelfMYIntegral
public import HarmonicMap.Defs.SelfNHProfiles
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Raw radial moments of RYV0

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

private theorem nh_ryv0_one (a : 𝔼) (ha : ‖a‖ = 1) :
    let ν := (μ).map (fun ξ : 𝕊 => (⟪(ξ : 𝔼), a⟫ : ℝ))
    let r := fun t : ℝ => Real.sqrt (1 - t ^ 2)
    (∫ t, (r t) * selfNHRYV0 (r t) ∂ν) =
      -80379529989633 / 28600000000 + 626190153 / 6553600 * Real.pi := by
  intro ν r
  let c : ℕ → ℝ
    | 1 => 5832 / 5
    | 2 => -354091419 / 100000
    | 3 => -707773 / 800
    | 4 => 8356358007 / 25600000
    | 5 => -334883 / 4000
    | 6 => -24691512861 / 640000000
    | 7 => -561 / 2000
    | 8 => 12532270851 / 3200000000
    | 10 => 607211253 / 3200000000
    | 12 => 944163 / 1600000000
    | _ => 0
  refine self_my_integral a ha (fun r =>
    r * selfNHRYV0 r) 13 c _ ?_ ?_
  · intro x
    norm_num [sum_range_succ, c, selfNHRYV0]
    ring
  · norm_num [sum_range_succ, c, selfWRMoment]
    ring

private theorem nh_ryv0_three (a : 𝔼) (ha : ‖a‖ = 1) :
    let ν := (μ).map (fun ξ : 𝕊 => (⟪(ξ : 𝔼), a⟫ : ℝ))
    let r := fun t : ℝ => Real.sqrt (1 - t ^ 2)
    (∫ t, (r t) * ((1 - (r t) ^ 2) - 1 / 9) * selfNHRYV0 (r t) ∂ν) =
      -8041052742347 / 1901900000000 + 153451207 / 19660800 * Real.pi := by
  intro ν r
  let c : ℕ → ℝ
    | 1 => 5184 / 5
    | 2 => -39343491 / 12500
    | 3 => -1757533 / 900
    | 4 => 12259409631 / 3200000
    | 5 => 29170721 / 36000
    | 6 => -230856961607 / 640000000
    | 7 => 1001657 / 12000
    | 8 => 134597360617 / 3200000000
    | 9 => 561 / 2000
    | 10 => -2398505503 / 640000000
    | 12 => -605532741 / 3200000000
    | 14 => -944163 / 1600000000
    | _ => 0
  refine self_my_integral a ha (fun r =>
    r * ((1 - r ^ 2) - 1 / 9) * selfNHRYV0 r) 15 c _ ?_ ?_
  · intro x
    norm_num [sum_range_succ, c, selfNHRYV0]
    ring
  · norm_num [sum_range_succ, c, selfWRMoment]
    ring

private theorem nh_ryv0_five (a : 𝔼) (ha : ‖a‖ = 1) :
    let ν := (μ).map (fun ξ : 𝕊 => (⟪(ξ : 𝔼), a⟫ : ℝ))
    let r := fun t : ℝ => Real.sqrt (1 - t ^ 2)
    (∫ t, (r t) * ((1 - (r t) ^ 2) ^ 2 - 6 / 13 * (1 - (r t) ^ 2) + 3 / 143) *
      selfNHRYV0 (r t) ∂ν) =
      -601769294277 / 33996462500000 + 694747077 / 2306867200 * Real.pi := by
  intro ν r
  let c : ℕ → ℝ
    | 1 => 93312 / 143
    | 2 => -32190129 / 16250
    | 3 => -297623 / 130
    | 4 => 257636716983 / 45760000
    | 5 => 70947023 / 28600
    | 6 => -18599987836809 / 4576000000
    | 7 => -7863149 / 10400
    | 8 => 35506629038061 / 91520000000
    | 9 => -4331039 / 52000
    | 10 => -370235534229 / 8320000000
    | 11 => -561 / 2000
    | 12 => 150789029283 / 41600000000
    | 14 => 7855979769 / 41600000000
    | 16 => 944163 / 1600000000
    | _ => 0
  refine self_my_integral a ha (fun r =>
    r * ((1 - r ^ 2) ^ 2 - 6 / 13 * (1 - r ^ 2) + 3 / 143) *
      selfNHRYV0 r) 17 c _ ?_ ?_
  · intro x
    norm_num [sum_range_succ, c, selfNHRYV0]
    ring
  · norm_num [sum_range_succ, c, selfWRMoment]
    ring

private theorem nh_ryv0_seven (a : 𝔼) (ha : ‖a‖ = 1) :
    let ν := (μ).map (fun ξ : 𝕊 => (⟪(ξ : 𝔼), a⟫ : ℝ))
    let r := fun t : ℝ => Real.sqrt (1 - t ^ 2)
    (∫ t, (r t) * ((1 - (r t) ^ 2) ^ 3 - 15 / 17 * (1 - (r t) ^ 2) ^ 2 +
        3 / 17 * (1 - (r t) ^ 2) - 1 / 221) * selfNHRYV0 (r t) ∂ν) =
      -1126940973 / 8885439062500 + 600101061 / 23173529600 * Real.pi := by
  intro ν r
  let c : ℕ → ℝ
    | 1 => 373248 / 1105
    | 2 => -41657814 / 40625
    | 3 => -10513466 / 5525
    | 4 => 26486026407 / 5200000
    | 5 => 408274271 / 110500
    | 6 => -8289224025489 / 1040000000
    | 7 => -645718683 / 221000
    | 8 => 44592680646693 / 10400000000
    | 9 => 566257 / 800
    | 10 => -3441102788511 / 8320000000
    | 11 => 332507 / 4000
    | 12 => 1938817377153 / 41600000000
    | 13 => 561 / 2000
    | 14 => -11249077599 / 3200000000
    | 16 => -120642489 / 640000000
    | 18 => -944163 / 1600000000
    | _ => 0
  refine self_my_integral a ha (fun r =>
    r * ((1 - r ^ 2) ^ 3 - 15 / 17 * (1 - r ^ 2) ^ 2 +
        3 / 17 * (1 - r ^ 2) - 1 / 221) * selfNHRYV0 r) 19 c _ ?_ ?_
  · intro x
    norm_num [sum_range_succ, c, selfNHRYV0]
    ring
  · norm_num [sum_range_succ, c, selfWRMoment]
    ring

private theorem nh_ryv0_square (a : 𝔼) (ha : ‖a‖ = 1) :
    let ν := (μ).map (fun ξ : 𝕊 => (⟪(ξ : 𝔼), a⟫ : ℝ))
    let r := fun t : ℝ => Real.sqrt (1 - t ^ 2)
    (∫ t, selfNHRYV0 (r t) ^ 2 ∂ν) =
      19658164704730488026075535932897 / 2099697600000000000000000 -
        338708904690357593721927 / 536870912000000000 * Real.pi := by
  intro ν r
  let c : ℕ → ℝ
    | 0 => 34012224 / 25
    | 1 => -258132644451 / 31250
    | 2 => 104742072329433561 / 10000000000
    | 3 => 140537635417701 / 20000000
    | 4 => -2207018245280641933 / 1280000000000
    | 5 => -3823777427355207 / 51200000000
    | 6 => 8638536679118004057833 / 16384000000000000
    | 7 => 395708086717857 / 16000000000
    | 8 => -1860248553571633597799 / 40960000000000000
    | 9 => -5380598265831 / 25600000000
    | 10 => 1125728815681296646971 / 409600000000000000
    | 11 => -1549588387326867 / 1600000000000
    | 12 => -46696897282680749259 / 256000000000000000
    | 13 => -224088464723211 / 6400000000000
    | 14 => 11073050077371586371 / 10240000000000000000
    | 15 => -328414825431 / 1600000000000
    | 16 => 7376607757797282873 / 5120000000000000000
    | 17 => -529675443 / 1600000000000
    | 18 => 416035531543800861 / 10240000000000000000
    | 20 => 573306398266239 / 2560000000000000000
    | 22 => 891443770569 / 2560000000000000000
    | _ => 0
  refine self_my_integral a ha (fun r =>
    selfNHRYV0 r ^ 2) 23 c _ ?_ ?_
  · intro x
    norm_num [sum_range_succ, c, selfNHRYV0]
    ring
  · norm_num [sum_range_succ, c, selfWRMoment]
    ring

/-- The monic projections and squared mass of RYV0. -/
theorem self_nh_raw_ryv0 (a : 𝔼) (ha : ‖a‖ = 1) :
    let ν := (μ).map (fun ξ : 𝕊 => (⟪(ξ : 𝔼), a⟫ : ℝ))
    selfNHRaw ν selfNHRYV0
      (-80379529989633 / 28600000000 + 626190153 / 6553600 * Real.pi)
      (-8041052742347 / 1901900000000 + 153451207 / 19660800 * Real.pi)
      (-601769294277 / 33996462500000 + 694747077 / 2306867200 * Real.pi)
      (-1126940973 / 8885439062500 + 600101061 / 23173529600 * Real.pi)
      (19658164704730488026075535932897 / 2099697600000000000000000 -
        338708904690357593721927 / 536870912000000000 * Real.pi) := by
  intro ν
  exact ⟨nh_ryv0_one a ha, nh_ryv0_three a ha, nh_ryv0_five a ha,
    nh_ryv0_seven a ha, nh_ryv0_square a ha⟩

end HarmonicMap
