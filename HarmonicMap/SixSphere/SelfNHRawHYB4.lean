module

public import HarmonicMap.SixSphere.SelfMYIntegral
public import HarmonicMap.Defs.SelfNHProfiles
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Raw radial moments of HYB4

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

private theorem nh_hyb4_one (a : 𝔼) (ha : ‖a‖ = 1) :
    let ν := (μ).map (fun ξ : 𝕊 => (⟪(ξ : 𝔼), a⟫ : ℝ))
    let r := fun t : ℝ => Real.sqrt (1 - t ^ 2)
    (∫ t, (r t) * selfNHHYB4 (r t) ∂ν) =
      -9822622681 / 46137344000 * Real.pi := by
  intro ν r
  let c : ℕ → ℝ
    | 1 => 62697 / 275
    | 3 => -80994779 / 82500
    | 5 => 407754527 / 330000
    | 7 => -149394317 / 440000
    | 9 => -2920619 / 20000
    | 11 => 16269 / 40000
    | _ => 0
  refine self_my_integral a ha (fun r =>
    r * selfNHHYB4 r) 12 c _ ?_ ?_
  · intro x
    norm_num [sum_range_succ, c, selfNHHYB4]
    ring
  · norm_num [sum_range_succ, c, selfWRMoment]
    ring

private theorem nh_hyb4_three (a : 𝔼) (ha : ‖a‖ = 1) :
    let ν := (μ).map (fun ξ : 𝕊 => (⟪(ξ : 𝔼), a⟫ : ℝ))
    let r := fun t : ℝ => Real.sqrt (1 - t ^ 2)
    (∫ t, (r t) * ((1 - (r t) ^ 2) - 1 / 9) * selfNHHYB4 (r t) ∂ν) =
      37110894941 / 830472192000 * Real.pi := by
  intro ν r
  let c : ℕ → ℝ
    | 1 => 167192 / 825
    | 3 => -204310033 / 185625
    | 5 => 308892413 / 148500
    | 7 => -304410443 / 198000
    | 9 => 830519909 / 3960000
    | 11 => 8783549 / 60000
    | 13 => -16269 / 40000
    | _ => 0
  refine self_my_integral a ha (fun r =>
    r * ((1 - r ^ 2) - 1 / 9) * selfNHHYB4 r) 14 c _ ?_ ?_
  · intro x
    norm_num [sum_range_succ, c, selfNHHYB4]
    ring
  · norm_num [sum_range_succ, c, selfWRMoment]
    ring

private theorem nh_hyb4_five (a : 𝔼) (ha : ‖a‖ = 1) :
    let ν := (μ).map (fun ξ : 𝕊 => (⟪(ξ : 𝔼), a⟫ : ℝ))
    let r := fun t : ℝ => Real.sqrt (1 - t ^ 2)
    (∫ t, (r t) * ((1 - (r t) ^ 2) ^ 2 - 6 / 13 * (1 - (r t) ^ 2) + 3 / 143) *
      selfNHHYB4 (r t) ∂ν) =
      312723990811 / 10556224307200 * Real.pi := by
  intro ν r
  let c : ℕ → ℝ
    | 1 => 1003152 / 7865
    | 3 => -530879216 / 589875
    | 5 => 477727387 / 196625
    | 7 => -12083222379 / 3932500
    | 9 => 3595624663 / 2145000
    | 11 => -655752241 / 5720000
    | 13 => -38130737 / 260000
    | 15 => 16269 / 40000
    | _ => 0
  refine self_my_integral a ha (fun r =>
    r * ((1 - r ^ 2) ^ 2 - 6 / 13 * (1 - r ^ 2) + 3 / 143) *
      selfNHHYB4 r) 16 c _ ?_ ?_
  · intro x
    norm_num [sum_range_succ, c, selfNHHYB4]
    ring
  · norm_num [sum_range_succ, c, selfWRMoment]
    ring

private theorem nh_hyb4_seven (a : 𝔼) (ha : ‖a‖ = 1) :
    let ν := (μ).map (fun ξ : 𝕊 => (⟪(ξ : 𝔼), a⟫ : ℝ))
    let r := fun t : ℝ => Real.sqrt (1 - t ^ 2)
    (∫ t, (r t) * ((1 - (r t) ^ 2) ^ 3 - 15 / 17 * (1 - (r t) ^ 2) ^ 2 +
        3 / 17 * (1 - (r t) ^ 2) - 1 / 221) * selfNHHYB4 (r t) ∂ν) =
      1917951175169 / 163141648384000 * Real.pi := by
  intro ν r
  let c : ℕ → ℝ
    | 1 => 4012608 / 60775
    | 3 => -2763026264 / 4558125
    | 5 => 119403242 / 53625
    | 7 => -741764241 / 178750
    | 9 => 11319330761 / 2805000
    | 11 => -12750721909 / 7293000
    | 13 => 355645 / 11968
    | 15 => 587569 / 4000
    | 17 => -16269 / 40000
    | _ => 0
  refine self_my_integral a ha (fun r =>
    r * ((1 - r ^ 2) ^ 3 - 15 / 17 * (1 - r ^ 2) ^ 2 +
        3 / 17 * (1 - r ^ 2) - 1 / 221) * selfNHHYB4 r) 18 c _ ?_ ?_
  · intro x
    norm_num [sum_range_succ, c, selfNHHYB4]
    ring
  · norm_num [sum_range_succ, c, selfWRMoment]
    ring

private theorem nh_hyb4_square (a : 𝔼) (ha : ‖a‖ = 1) :
    let ν := (μ).map (fun ξ : 𝕊 => (⟪(ξ : 𝔼), a⟫ : ℝ))
    let r := fun t : ℝ => Real.sqrt (1 - t ^ 2)
    (∫ t, selfNHHYB4 (r t) ^ 2 ∂ν) =
      362709625197237037 / 5272311966796875 := by
  intro ν r
  let c : ℕ → ℝ
    | 0 => 3930913809 / 75625
    | 2 => -1692709886321 / 3781250
    | 4 => 10394902062156691 / 6806250000
    | 6 => -17566733643264029 / 6806250000
    | 8 => 231613396066676587 / 108900000000
    | 10 => -13361971491491257 / 24200000000
    | 12 => -143105474898301973 / 580800000000
    | 14 => 88149277264413 / 880000000
    | 16 => 16839076491479 / 800000000
    | 18 => -47515550511 / 400000000
    | 20 => 264680361 / 1600000000
    | _ => 0
  refine self_my_integral a ha (fun r =>
    selfNHHYB4 r ^ 2) 21 c _ ?_ ?_
  · intro x
    norm_num [sum_range_succ, c, selfNHHYB4]
    ring
  · norm_num [sum_range_succ, c, selfWRMoment]

/-- The monic projections and squared mass of HYB4. -/
theorem self_nh_raw_hyb4 (a : 𝔼) (ha : ‖a‖ = 1) :
    let ν := (μ).map (fun ξ : 𝕊 => (⟪(ξ : 𝔼), a⟫ : ℝ))
    selfNHRaw ν selfNHHYB4
      (-9822622681 / 46137344000 * Real.pi)
      (37110894941 / 830472192000 * Real.pi)
      (312723990811 / 10556224307200 * Real.pi)
      (1917951175169 / 163141648384000 * Real.pi)
      (362709625197237037 / 5272311966796875) := by
  intro ν
  exact ⟨nh_hyb4_one a ha, nh_hyb4_three a ha, nh_hyb4_five a ha,
    nh_hyb4_seven a ha, nh_hyb4_square a ha⟩

end HarmonicMap
