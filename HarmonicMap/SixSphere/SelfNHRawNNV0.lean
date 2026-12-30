module

public import HarmonicMap.SixSphere.SelfMYIntegral
public import HarmonicMap.Defs.SelfNHProfiles
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Raw radial moments of NNV0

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

private theorem nh_nnv0_one (a : 𝔼) (ha : ‖a‖ = 1) :
    let ν := (μ).map (fun ξ : 𝕊 => (⟪(ξ : 𝔼), a⟫ : ℝ))
    let r := fun t : ℝ => Real.sqrt (1 - t ^ 2)
    (∫ t, (r t) * selfNHNNV0 (r t) ∂ν) =
      3757 / 16 - 99569847 / 6553600 * Real.pi := by
  intro ν r
  let c : ℕ → ℝ
    | 1 => 512 / 5
    | 2 => 9537 / 32
    | 3 => -80573 / 800
    | 4 => -867 / 32
    | 5 => -334883 / 4000
    | 7 => -561 / 2000
    | _ => 0
  refine self_my_integral a ha (fun r =>
    r * selfNHNNV0 r) 8 c _ ?_ ?_
  · intro x
    norm_num [sum_range_succ, c, selfNHNNV0]
    ring
  · norm_num [sum_range_succ, c, selfWRMoment]
    ring

private theorem nh_nnv0_three (a : 𝔼) (ha : ‖a‖ = 1) :
    let ν := (μ).map (fun ξ : 𝕊 => (⟪(ξ : 𝔼), a⟫ : ℝ))
    let r := fun t : ℝ => Real.sqrt (1 - t ^ 2)
    (∫ t, (r t) * ((1 - (r t) ^ 2) - 1 / 9) * selfNHNNV0 (r t) ∂ν) =
      289 / 693 + 24427207 / 19660800 * Real.pi := by
  intro ν r
  let c : ℕ → ℝ
    | 1 => 4096 / 45
    | 2 => 3179 / 12
    | 3 => -172733 / 900
    | 4 => -30923 / 96
    | 5 => 946721 / 36000
    | 6 => 867 / 32
    | 7 => 1001657 / 12000
    | 9 => 561 / 2000
    | _ => 0
  refine self_my_integral a ha (fun r =>
    r * ((1 - r ^ 2) - 1 / 9) * selfNHNNV0 r) 10 c _ ?_ ?_
  · intro x
    norm_num [sum_range_succ, c, selfNHNNV0]
    ring
  · norm_num [sum_range_succ, c, selfWRMoment]
    ring

private theorem nh_nnv0_five (a : 𝔼) (ha : ‖a‖ = 1) :
    let ν := (μ).map (fun ξ : 𝕊 => (⟪(ξ : 𝔼), a⟫ : ℝ))
    let r := fun t : ℝ => Real.sqrt (1 - t ^ 2)
    (∫ t, (r t) * ((1 - (r t) ^ 2) ^ 2 - 6 / 13 * (1 - (r t) ^ 2) + 3 / 143) *
      selfNHNNV0 (r t) ∂ν) =
      623648001 / 29989273600 * Real.pi := by
  intro ν r
  let c : ℕ → ℝ
    | 1 => 8192 / 143
    | 2 => 4335 / 26
    | 3 => -305853 / 1430
    | 4 => -541875 / 1144
    | 5 => 6020623 / 28600
    | 6 => 141321 / 416
    | 7 => 290451 / 10400
    | 8 => -867 / 32
    | 9 => -4331039 / 52000
    | 11 => -561 / 2000
    | _ => 0
  refine self_my_integral a ha (fun r =>
    r * ((1 - r ^ 2) ^ 2 - 6 / 13 * (1 - r ^ 2) + 3 / 143) *
      selfNHNNV0 r) 12 c _ ?_ ?_
  · intro x
    norm_num [sum_range_succ, c, selfNHNNV0]
    ring
  · norm_num [sum_range_succ, c, selfWRMoment]
    ring

private theorem nh_nnv0_seven (a : 𝔼) (ha : ‖a‖ = 1) :
    let ν := (μ).map (fun ξ : 𝕊 => (⟪(ξ : 𝔼), a⟫ : ℝ))
    let r := fun t : ℝ => Real.sqrt (1 - t ^ 2)
    (∫ t, (r t) * ((1 - (r t) ^ 2) ^ 3 - 15 / 17 * (1 - (r t) ^ 2) ^ 2 +
        3 / 17 * (1 - (r t) ^ 2) - 1 / 221) * selfNHNNV0 (r t) ∂ν) =
      3980697 / 1782579200 * Real.pi := by
  intro ν r
  let c : ℕ → ℝ
    | 1 => 32768 / 1105
    | 2 => 1122 / 13
    | 3 => -959866 / 5525
    | 4 => -22287 / 52
    | 5 => 36994271 / 110500
    | 6 => 5355 / 8
    | 7 => -43662683 / 221000
    | 8 => -11373 / 32
    | 9 => -60943 / 800
    | 10 => 867 / 32
    | 11 => 332507 / 4000
    | 13 => 561 / 2000
    | _ => 0
  refine self_my_integral a ha (fun r =>
    r * ((1 - r ^ 2) ^ 3 - 15 / 17 * (1 - r ^ 2) ^ 2 +
        3 / 17 * (1 - r ^ 2) - 1 / 221) * selfNHNNV0 r) 14 c _ ?_ ?_
  · intro x
    norm_num [sum_range_succ, c, selfNHNNV0]
    ring
  · norm_num [sum_range_succ, c, selfWRMoment]
    ring

private theorem nh_nnv0_square (a : 𝔼) (ha : ‖a‖ = 1) :
    let ν := (μ).map (fun ξ : 𝕊 => (⟪(ξ : 𝔼), a⟫ : ℝ))
    let r := fun t : ℝ => Real.sqrt (1 - t ^ 2)
    (∫ t, selfNHNNV0 (r t) ^ 2 ∂ν) =
      125654628712883 / 1848000000 - 108225375741 / 13107200 * Real.pi := by
  intro ν r
  let c : ℕ → ℝ
    | 0 => 262144 / 25
    | 1 => 305184 / 5
    | 2 => 8729080061 / 128000
    | 3 => -839449341 / 12800
    | 4 => -2963432313 / 128000
    | 5 => -177780951 / 4000
    | 6 => 56130255563 / 3200000
    | 7 => 279643047 / 64000
    | 8 => 113050652749 / 16000000
    | 9 => 486387 / 32000
    | 10 => 187869363 / 4000000
    | 12 => 314721 / 4000000
    | _ => 0
  refine self_my_integral a ha (fun r =>
    selfNHNNV0 r ^ 2) 13 c _ ?_ ?_
  · intro x
    norm_num [sum_range_succ, c, selfNHNNV0]
    ring
  · norm_num [sum_range_succ, c, selfWRMoment]
    ring

/-- The monic projections and squared mass of NNV0. -/
theorem self_nh_raw_nnv0 (a : 𝔼) (ha : ‖a‖ = 1) :
    let ν := (μ).map (fun ξ : 𝕊 => (⟪(ξ : 𝔼), a⟫ : ℝ))
    selfNHRaw ν selfNHNNV0
      (3757 / 16 - 99569847 / 6553600 * Real.pi)
      (289 / 693 + 24427207 / 19660800 * Real.pi)
      (623648001 / 29989273600 * Real.pi)
      (3980697 / 1782579200 * Real.pi)
      (125654628712883 / 1848000000 - 108225375741 / 13107200 * Real.pi) := by
  intro ν
  exact ⟨nh_nnv0_one a ha, nh_nnv0_three a ha, nh_nnv0_five a ha,
    nh_nnv0_seven a ha, nh_nnv0_square a ha⟩

end HarmonicMap
