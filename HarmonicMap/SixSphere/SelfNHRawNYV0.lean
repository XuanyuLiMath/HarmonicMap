module

public import HarmonicMap.SixSphere.SelfMYIntegral
public import HarmonicMap.Defs.SelfNHProfiles
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Raw radial moments of NYV0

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

private theorem nh_nyv0_one (a : 𝔼) (ha : ‖a‖ = 1) :
    let ν := (μ).map (fun ξ : 𝕊 => (⟪(ξ : 𝔼), a⟫ : ℝ))
    let r := fun t : ℝ => Real.sqrt (1 - t ^ 2)
    (∫ t, (r t) * selfNHNYV0 (r t) ∂ν) =
      -3757 / 4 + 418830153 / 6553600 * Real.pi := by
  intro ν r
  let c : ℕ → ℝ
    | 1 => 4312 / 5
    | 2 => -9537 / 8
    | 3 => -528573 / 800
    | 4 => 867 / 8
    | 5 => -334883 / 4000
    | 7 => -561 / 2000
    | _ => 0
  refine self_my_integral a ha (fun r =>
    r * selfNHNYV0 r) 8 c _ ?_ ?_
  · intro x
    norm_num [sum_range_succ, c, selfNHNYV0]
    ring
  · norm_num [sum_range_succ, c, selfWRMoment]
    ring

private theorem nh_nyv0_three (a : 𝔼) (ha : ‖a‖ = 1) :
    let ν := (μ).map (fun ξ : 𝕊 => (⟪(ξ : 𝔼), a⟫ : ℝ))
    let r := fun t : ℝ => Real.sqrt (1 - t ^ 2)
    (∫ t, (r t) * ((1 - (r t) ^ 2) - 1 / 9) * selfNHNYV0 (r t) ∂ν) =
      -1156 / 693 + 116587207 / 19660800 * Real.pi := by
  intro ν r
  let c : ℕ → ℝ
    | 1 => 34496 / 45
    | 2 => -3179 / 3
    | 3 => -434911 / 300
    | 4 => 30923 / 24
    | 5 => 21106721 / 36000
    | 6 => -867 / 8
    | 7 => 1001657 / 12000
    | 9 => 561 / 2000
    | _ => 0
  refine self_my_integral a ha (fun r =>
    r * ((1 - r ^ 2) - 1 / 9) * selfNHNYV0 r) 10 c _ ?_ ?_
  · intro x
    norm_num [sum_range_succ, c, selfNHNYV0]
    ring
  · norm_num [sum_range_succ, c, selfWRMoment]
    ring

private theorem nh_nyv0_five (a : 𝔼) (ha : ‖a‖ = 1) :
    let ν := (μ).map (fun ξ : 𝕊 => (⟪(ξ : 𝔼), a⟫ : ℝ))
    let r := fun t : ℝ => Real.sqrt (1 - t ^ 2)
    (∫ t, (r t) * ((1 - (r t) ^ 2) ^ 2 - 6 / 13 * (1 - (r t) ^ 2) + 3 / 143) *
      selfNHNYV0 (r t) ∂ν) =
      6629408001 / 29989273600 * Real.pi := by
  intro ν r
  let c : ℕ → ℝ
    | 1 => 6272 / 13
    | 2 => -8670 / 13
    | 3 => -2425853 / 1430
    | 4 => 541875 / 286
    | 5 => 52396623 / 28600
    | 6 => -141321 / 104
    | 7 => -5533549 / 10400
    | 8 => 867 / 8
    | 9 => -4331039 / 52000
    | 11 => -561 / 2000
    | _ => 0
  refine self_my_integral a ha (fun r =>
    r * ((1 - r ^ 2) ^ 2 - 6 / 13 * (1 - r ^ 2) + 3 / 143) *
      selfNHNYV0 r) 12 c _ ?_ ?_
  · intro x
    norm_num [sum_range_succ, c, selfNHNYV0]
    ring
  · norm_num [sum_range_succ, c, selfWRMoment]
    ring

private theorem nh_nyv0_seven (a : 𝔼) (ha : ‖a‖ = 1) :
    let ν := (μ).map (fun ξ : 𝕊 => (⟪(ξ : 𝔼), a⟫ : ℝ))
    let r := fun t : ℝ => Real.sqrt (1 - t ^ 2)
    (∫ t, (r t) * ((1 - (r t) ^ 2) ^ 3 - 15 / 17 * (1 - (r t) ^ 2) ^ 2 +
        3 / 17 * (1 - (r t) ^ 2) - 1 / 221) * selfNHNYV0 (r t) ∂ν) =
      443429061 / 23173529600 * Real.pi := by
  intro ν r
  let c : ℕ → ℝ
    | 1 => 275968 / 1105
    | 2 => -4488 / 13
    | 3 => -7783866 / 5525
    | 4 => 22287 / 13
    | 5 => 302194271 / 110500
    | 6 => -5355 / 2
    | 7 => -473702683 / 221000
    | 8 => 11373 / 8
    | 9 => 387057 / 800
    | 10 => -867 / 8
    | 11 => 332507 / 4000
    | 13 => 561 / 2000
    | _ => 0
  refine self_my_integral a ha (fun r =>
    r * ((1 - r ^ 2) ^ 3 - 15 / 17 * (1 - r ^ 2) ^ 2 +
        3 / 17 * (1 - r ^ 2) - 1 / 221) * selfNHNYV0 r) 14 c _ ?_ ?_
  · intro x
    norm_num [sum_range_succ, c, selfNHNYV0]
    ring
  · norm_num [sum_range_succ, c, selfWRMoment]
    ring

private theorem nh_nyv0_square (a : 𝔼) (ha : ‖a‖ = 1) :
    let ν := (μ).map (fun ξ : 𝕊 => (⟪(ξ : 𝔼), a⟫ : ℝ))
    let r := fun t : ℝ => Real.sqrt (1 - t ^ 2)
    (∫ t, selfNHNYV0 (r t) ^ 2 ∂ν) =
      3303177692618513 / 3003000000 - 463162304259 / 3276800 * Real.pi := by
  intro ν r
  let c : ℕ → ℝ
    | 0 => 18593344 / 25
    | 1 => -10280886 / 5
    | 2 => 2252469021 / 8000
    | 3 => 5639161341 / 3200
    | 4 => 4320168917 / 128000
    | 5 => 56400951 / 1000
    | 6 => 195028246719 / 1600000
    | 7 => -279643047 / 16000
    | 8 => 118077212749 / 16000000
    | 9 => -486387 / 8000
    | 10 => 187869363 / 4000000
    | 12 => 314721 / 4000000
    | _ => 0
  refine self_my_integral a ha (fun r =>
    selfNHNYV0 r ^ 2) 13 c _ ?_ ?_
  · intro x
    norm_num [sum_range_succ, c, selfNHNYV0]
    ring
  · norm_num [sum_range_succ, c, selfWRMoment]
    ring

/-- The monic projections and squared mass of NYV0. -/
theorem self_nh_raw_nyv0 (a : 𝔼) (ha : ‖a‖ = 1) :
    let ν := (μ).map (fun ξ : 𝕊 => (⟪(ξ : 𝔼), a⟫ : ℝ))
    selfNHRaw ν selfNHNYV0
      (-3757 / 4 + 418830153 / 6553600 * Real.pi)
      (-1156 / 693 + 116587207 / 19660800 * Real.pi)
      (6629408001 / 29989273600 * Real.pi)
      (443429061 / 23173529600 * Real.pi)
      (3303177692618513 / 3003000000 - 463162304259 / 3276800 * Real.pi) := by
  intro ν
  exact ⟨nh_nyv0_one a ha, nh_nyv0_three a ha, nh_nyv0_five a ha,
    nh_nyv0_seven a ha, nh_nyv0_square a ha⟩

end HarmonicMap
