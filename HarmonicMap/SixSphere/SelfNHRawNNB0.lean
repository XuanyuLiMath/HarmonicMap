module

public import HarmonicMap.SixSphere.SelfMYIntegral
public import HarmonicMap.Defs.SelfNHProfiles
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Raw radial moments of NNB0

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

private theorem nh_nnb0_one (a : 𝔼) (ha : ‖a‖ = 1) :
    let ν := (μ).map (fun ξ : 𝕊 => (⟪(ξ : 𝔼), a⟫ : ℝ))
    let r := fun t : ℝ => Real.sqrt (1 - t ^ 2)
    (∫ t, (r t) * selfNHNNB0 (r t) ∂ν) =
      -8177 / 200 - 2887237887 / 131072000 * Real.pi := by
  intro ν r
  let c : ℕ → ℝ
    | 1 => 115891 / 400
    | 2 => -20757 / 400
    | 3 => -7787479 / 40000
    | 4 => 1887 / 400
    | 5 => -4948787 / 20000
    | 7 => 16269 / 40000
    | _ => 0
  refine self_my_integral a ha (fun r =>
    r * selfNHNNB0 r) 8 c _ ?_ ?_
  · intro x
    norm_num [sum_range_succ, c, selfNHNNB0]
    ring
  · norm_num [sum_range_succ, c, selfWRMoment]
    ring

private theorem nh_nnb0_three (a : 𝔼) (ha : ‖a‖ = 1) :
    let ν := (μ).map (fun ξ : 𝕊 => (⟪(ξ : 𝔼), a⟫ : ℝ))
    let r := fun t : ℝ => Real.sqrt (1 - t ^ 2)
    (∫ t, (r t) * ((1 - (r t) ^ 2) - 1 / 9) * selfNHNNB0 (r t) ∂ν) =
      -1258 / 17325 + 2607636763 / 786432000 * Real.pi := by
  intro ν r
  let c : ℕ → ℝ
    | 1 => 115891 / 450
    | 2 => -6919 / 150
    | 3 => -41650433 / 90000
    | 4 => 67303 / 1200
    | 5 => -9093281 / 360000
    | 6 => -1887 / 400
    | 7 => 14868053 / 60000
    | 9 => -16269 / 40000
    | _ => 0
  refine self_my_integral a ha (fun r =>
    r * ((1 - r ^ 2) - 1 / 9) * selfNHNNB0 r) 10 c _ ?_ ?_
  · intro x
    norm_num [sum_range_succ, c, selfNHNNB0]
    ring
  · norm_num [sum_range_succ, c, selfWRMoment]
    ring

private theorem nh_nnb0_five (a : 𝔼) (ha : ‖a‖ = 1) :
    let ν := (μ).map (fun ξ : 𝕊 => (⟪(ξ : 𝔼), a⟫ : ℝ))
    let r := fun t : ℝ => Real.sqrt (1 - t ^ 2)
    (∫ t, (r t) * ((1 - (r t) ^ 2) ^ 2 - 6 / 13 * (1 - (r t) ^ 2) + 3 / 143) *
      selfNHNNB0 (r t) ∂ν) =
      32530337979 / 599785472000 * Real.pi := by
  intro ν r
  let c : ℕ → ℝ
    | 1 => 115891 / 715
    | 2 => -1887 / 65
    | 3 => -9914376 / 17875
    | 4 => 47175 / 572
    | 5 => 64467019 / 143000
    | 6 => -307581 / 5200
    | 7 => 96832573 / 520000
    | 8 => 1887 / 400
    | 9 => -64496921 / 260000
    | 11 => 16269 / 40000
    | _ => 0
  refine self_my_integral a ha (fun r =>
    r * ((1 - r ^ 2) ^ 2 - 6 / 13 * (1 - r ^ 2) + 3 / 143) *
      selfNHNNB0 r) 12 c _ ?_ ?_
  · intro x
    norm_num [sum_range_succ, c, selfNHNNB0]
    ring
  · norm_num [sum_range_succ, c, selfWRMoment]
    ring

private theorem nh_nnb0_seven (a : 𝔼) (ha : ‖a‖ = 1) :
    let ν := (μ).map (fun ξ : 𝕊 => (⟪(ξ : 𝔼), a⟫ : ℝ))
    let r := fun t : ℝ => Real.sqrt (1 - t ^ 2)
    (∫ t, (r t) * ((1 - (r t) ^ 2) ^ 3 - 15 / 17 * (1 - (r t) ^ 2) ^ 2 +
        3 / 17 * (1 - (r t) ^ 2) - 1 / 221) * selfNHNNB0 (r t) ∂ν) =
      11335980603 / 1853882368000 * Real.pi := by
  intro ν r
  let c : ℕ → ℝ
    | 1 => 463564 / 5525
    | 2 => -4884 / 325
    | 3 => -128568683 / 276250
    | 4 => 48507 / 650
    | 5 => 902493439 / 1105000
    | 6 => -2331 / 20
    | 7 => -389580871 / 1105000
    | 8 => 24753 / 400
    | 9 => -224315977 / 680000
    | 10 => -1887 / 400
    | 11 => 4966013 / 20000
    | 13 => -16269 / 40000
    | _ => 0
  refine self_my_integral a ha (fun r =>
    r * ((1 - r ^ 2) ^ 3 - 15 / 17 * (1 - r ^ 2) ^ 2 +
        3 / 17 * (1 - r ^ 2) - 1 / 221) * selfNHNNB0 r) 14 c _ ?_ ?_
  · intro x
    norm_num [sum_range_succ, c, selfNHNNB0]
    ring
  · norm_num [sum_range_succ, c, selfWRMoment]
    ring

private theorem nh_nnb0_square (a : 𝔼) (ha : ‖a‖ = 1) :
    let ν := (μ).map (fun ξ : 𝕊 => (⟪(ξ : 𝔼), a⟫ : ℝ))
    let r := fun t : ℝ => Real.sqrt (1 - t ^ 2)
    (∫ t, selfNHNNB0 (r t) ^ 2 ∂ν) =
      293371844894803 / 20020000000 + 21706973883747 / 10485760000 * Real.pi := by
  intro ν r
  let c : ℕ → ℝ
    | 0 => 13430723881 / 160000
    | 1 => -2405549487 / 80000
    | 2 => -880956076339 / 8000000
    | 3 => 183513333303 / 8000000
    | 4 => -169546489691359 / 1600000000
    | 5 => 38149794129 / 1600000
    | 6 => 38641748294423 / 400000000
    | 7 => -19014417771 / 8000000
    | 8 => 48854291046887 / 800000000
    | 9 => 30699603 / 8000000
    | 10 => -80511815703 / 400000000
    | 12 => 264680361 / 1600000000
    | _ => 0
  refine self_my_integral a ha (fun r =>
    selfNHNNB0 r ^ 2) 13 c _ ?_ ?_
  · intro x
    norm_num [sum_range_succ, c, selfNHNNB0]
    ring
  · norm_num [sum_range_succ, c, selfWRMoment]
    ring

/-- The monic projections and squared mass of NNB0. -/
theorem self_nh_raw_nnb0 (a : 𝔼) (ha : ‖a‖ = 1) :
    let ν := (μ).map (fun ξ : 𝕊 => (⟪(ξ : 𝔼), a⟫ : ℝ))
    selfNHRaw ν selfNHNNB0
      (-8177 / 200 - 2887237887 / 131072000 * Real.pi)
      (-1258 / 17325 + 2607636763 / 786432000 * Real.pi)
      (32530337979 / 599785472000 * Real.pi)
      (11335980603 / 1853882368000 * Real.pi)
      (293371844894803 / 20020000000 + 21706973883747 / 10485760000 * Real.pi) := by
  intro ν
  exact ⟨nh_nnb0_one a ha, nh_nnb0_three a ha, nh_nnb0_five a ha,
    nh_nnb0_seven a ha, nh_nnb0_square a ha⟩

end HarmonicMap
