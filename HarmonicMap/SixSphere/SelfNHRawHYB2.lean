module

public import HarmonicMap.SixSphere.SelfMYIntegral
public import HarmonicMap.Defs.SelfNHProfiles
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Raw radial moments of HYB2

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

private theorem nh_hyb2_one (a : 𝔼) (ha : ‖a‖ = 1) :
    let ν := (μ).map (fun ξ : 𝕊 => (⟪(ξ : 𝔼), a⟫ : ℝ))
    let r := fun t : ℝ => Real.sqrt (1 - t ^ 2)
    (∫ t, (r t) * selfNHHYB2 (r t) ∂ν) =
      5406422619 / 1835008000 * Real.pi := by
  intro ν r
  let c : ℕ → ℝ
    | 1 => 564273 / 1400
    | 3 => -122814287 / 140000
    | 5 => 89706909 / 280000
    | 7 => 5942579 / 35000
    | 9 => -16269 / 40000
    | _ => 0
  refine self_my_integral a ha (fun r =>
    r * selfNHHYB2 r) 10 c _ ?_ ?_
  · intro x
    norm_num [sum_range_succ, c, selfNHHYB2]
    ring
  · norm_num [sum_range_succ, c, selfWRMoment]
    ring

private theorem nh_hyb2_three (a : 𝔼) (ha : ‖a‖ = 1) :
    let ν := (μ).map (fun ξ : 𝕊 => (⟪(ξ : 𝔼), a⟫ : ℝ))
    let r := fun t : ℝ => Real.sqrt (1 - t ^ 2)
    (∫ t, (r t) * ((1 - (r t) ^ 2) - 1 / 9) * selfNHHYB2 (r t) ∂ν) =
      58522683929 / 88080384000 * Real.pi := by
  intro ν r
  let c : ℕ → ℝ
    | 1 => 62697 / 175
    | 3 => -372589999 / 315000
    | 5 => 488052073 / 420000
    | 7 => -3416297 / 20160
    | 9 => -8932849 / 52500
    | 11 => 16269 / 40000
    | _ => 0
  refine self_my_integral a ha (fun r =>
    r * ((1 - r ^ 2) - 1 / 9) * selfNHHYB2 r) 12 c _ ?_ ?_
  · intro x
    norm_num [sum_range_succ, c, selfNHHYB2]
    ring
  · norm_num [sum_range_succ, c, selfWRMoment]
    ring

private theorem nh_hyb2_five (a : 𝔼) (ha : ‖a‖ = 1) :
    let ν := (μ).map (fun ξ : 𝕊 => (⟪(ξ : 𝔼), a⟫ : ℝ))
    let r := fun t : ℝ => Real.sqrt (1 - t ^ 2)
    (∫ t, (r t) * ((1 - (r t) ^ 2) ^ 2 - 6 / 13 * (1 - (r t) ^ 2) + 3 / 143) *
      selfNHHYB2 (r t) ∂ν) =
      1764573184659 / 8396996608000 * Real.pi := by
  intro ν r
  let c : ℕ → ℝ
    | 1 => 1128546 / 5005
    | 3 => -19856383 / 17875
    | 5 => 193382617 / 100100
    | 7 => -25528577751 / 20020000
    | 9 => 214548937 / 3640000
    | 11 => 155076469 / 910000
    | 13 => -16269 / 40000
    | _ => 0
  refine self_my_integral a ha (fun r =>
    r * ((1 - r ^ 2) ^ 2 - 6 / 13 * (1 - r ^ 2) + 3 / 143) *
      selfNHHYB2 r) 14 c _ ?_ ?_
  · intro x
    norm_num [sum_range_succ, c, selfNHHYB2]
    ring
  · norm_num [sum_range_succ, c, selfWRMoment]
    ring

private theorem nh_hyb2_seven (a : 𝔼) (ha : ‖a‖ = 1) :
    let ν := (μ).map (fun ξ : 𝕊 => (⟪(ξ : 𝔼), a⟫ : ℝ))
    let r := fun t : ℝ => Real.sqrt (1 - t ^ 2)
    (∫ t, (r t) * ((1 - (r t) ^ 2) ^ 3 - 15 / 17 * (1 - (r t) ^ 2) ^ 2 +
        3 / 17 * (1 - (r t) ^ 2) - 1 / 221) * selfNHHYB2 (r t) ∂ν) =
      2334954309 / 234881024000 * Real.pi := by
  intro ν r
  let c : ℕ → ℝ
    | 1 => 4514184 / 38675
    | 3 => -795794749 / 966875
    | 5 => 8449581879 / 3867500
    | 7 => -20605124299 / 7735000
    | 9 => 1163239751 / 884000
    | 11 => 189178491 / 4760000
    | 13 => -11945449 / 70000
    | 15 => 16269 / 40000
    | _ => 0
  refine self_my_integral a ha (fun r =>
    r * ((1 - r ^ 2) ^ 3 - 15 / 17 * (1 - r ^ 2) ^ 2 +
        3 / 17 * (1 - r ^ 2) - 1 / 221) * selfNHHYB2 r) 16 c _ ?_ ?_
  · intro x
    norm_num [sum_range_succ, c, selfNHHYB2]
    ring
  · norm_num [sum_range_succ, c, selfWRMoment]
    ring

private theorem nh_hyb2_square (a : 𝔼) (ha : ‖a‖ = 1) :
    let ν := (μ).map (fun ξ : 𝕊 => (⟪(ξ : 𝔼), a⟫ : ℝ))
    let r := fun t : ℝ => Real.sqrt (1 - t ^ 2)
    (∫ t, selfNHHYB2 (r t) ^ 2 ∂ν) =
      196824794009425889 / 169744575000000 := by
  intro ν r
  let c : ℕ → ℝ
    | 0 => 318404018529 / 1960000
    | 2 => -69300786168351 / 98000000
    | 4 => 20145267757534069 / 19600000000
    | 6 => -8334700563755283 / 19600000000
    | 8 => -3066610041785371 / 15680000000
    | 10 => 429269606751933 / 3920000000
    | 12 => 223967950712413 / 7840000000
    | 14 => -96679817751 / 700000000
    | 16 => 264680361 / 1600000000
    | _ => 0
  refine self_my_integral a ha (fun r =>
    selfNHHYB2 r ^ 2) 17 c _ ?_ ?_
  · intro x
    norm_num [sum_range_succ, c, selfNHHYB2]
    ring
  · norm_num [sum_range_succ, c, selfWRMoment]

/-- The monic projections and squared mass of HYB2. -/
theorem self_nh_raw_hyb2 (a : 𝔼) (ha : ‖a‖ = 1) :
    let ν := (μ).map (fun ξ : 𝕊 => (⟪(ξ : 𝔼), a⟫ : ℝ))
    selfNHRaw ν selfNHHYB2
      (5406422619 / 1835008000 * Real.pi)
      (58522683929 / 88080384000 * Real.pi)
      (1764573184659 / 8396996608000 * Real.pi)
      (2334954309 / 234881024000 * Real.pi)
      (196824794009425889 / 169744575000000) := by
  intro ν
  exact ⟨nh_hyb2_one a ha, nh_hyb2_three a ha, nh_hyb2_five a ha,
    nh_hyb2_seven a ha, nh_hyb2_square a ha⟩

end HarmonicMap
