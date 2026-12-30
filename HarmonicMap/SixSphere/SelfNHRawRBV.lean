module

public import HarmonicMap.SixSphere.SelfMYIntegral
public import HarmonicMap.Defs.SelfNHProfiles
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Raw radial moments of RBV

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

private theorem nh_rbv_one (a : 𝔼) (ha : ‖a‖ = 1) :
    let ν := (μ).map (fun ξ : 𝕊 => (⟪(ξ : 𝔼), a⟫ : ℝ))
    let r := fun t : ℝ => Real.sqrt (1 - t ^ 2)
    (∫ t, (r t) * selfNHRBV (r t) ∂ν) =
      -6915865263 / 262144000 * Real.pi := by
  intro ν r
  let c : ℕ → ℝ
    | 1 => 272379 / 400
    | 3 => -111044423 / 80000
    | 5 => 57810123 / 160000
    | 7 => 35135787 / 160000
    | 9 => 11781 / 16000
    | _ => 0
  refine self_my_integral a ha (fun r =>
    r * selfNHRBV r) 10 c _ ?_ ?_
  · intro x
    norm_num [sum_range_succ, c, selfNHRBV]
    ring
  · norm_num [sum_range_succ, c, selfWRMoment]
    ring

private theorem nh_rbv_three (a : 𝔼) (ha : ‖a‖ = 1) :
    let ν := (μ).map (fun ξ : 𝕊 => (⟪(ξ : 𝔼), a⟫ : ℝ))
    let r := fun t : ℝ => Real.sqrt (1 - t ^ 2)
    (∫ t, (r t) * ((1 - (r t) ^ 2) - 1 / 9) * selfNHRBV (r t) ∂ν) =
      64396092469 / 25165824000 * Real.pi := by
  intro ν r
  let c : ℕ → ℝ
    | 1 => 90793 / 150
    | 3 => -86164849 / 45000
    | 5 => 136737811 / 80000
    | 7 => -79734937 / 480000
    | 9 => -35031067 / 160000
    | 11 => -11781 / 16000
    | _ => 0
  refine self_my_integral a ha (fun r =>
    r * ((1 - r ^ 2) - 1 / 9) * selfNHRBV r) 12 c _ ?_ ?_
  · intro x
    norm_num [sum_range_succ, c, selfNHRBV]
    ring
  · norm_num [sum_range_succ, c, selfWRMoment]
    ring

private theorem nh_rbv_five (a : 𝔼) (ha : ‖a‖ = 1) :
    let ν := (μ).map (fun ξ : 𝕊 => (⟪(ξ : 𝔼), a⟫ : ℝ))
    let r := fun t : ℝ => Real.sqrt (1 - t ^ 2)
    (∫ t, (r t) * ((1 - (r t) ^ 2) ^ 2 - 6 / 13 * (1 - (r t) ^ 2) + 3 / 143) *
      selfNHRBV (r t) ∂ν) =
      37905837159 / 119957094400 * Real.pi := by
  intro ν r
  let c : ℕ → ℝ
    | 1 => 272379 / 715
    | 3 => -260852873 / 143000
    | 5 => 1726610869 / 572000
    | 7 => -20833034539 / 11440000
    | 9 => 49672659 / 2080000
    | 11 => 454409031 / 2080000
    | 13 => 11781 / 16000
    | _ => 0
  refine self_my_integral a ha (fun r =>
    r * ((1 - r ^ 2) ^ 2 - 6 / 13 * (1 - r ^ 2) + 3 / 143) *
      selfNHRBV r) 14 c _ ?_ ?_
  · intro x
    norm_num [sum_range_succ, c, selfNHRBV]
    ring
  · norm_num [sum_range_succ, c, selfWRMoment]
    ring

private theorem nh_rbv_seven (a : 𝔼) (ha : ‖a‖ = 1) :
    let ν := (μ).map (fun ξ : 𝕊 => (⟪(ξ : 𝔼), a⟫ : ℝ))
    let r := fun t : ℝ => Real.sqrt (1 - t ^ 2)
    (∫ t, (r t) * ((1 - (r t) ^ 2) ^ 3 - 15 / 17 * (1 - (r t) ^ 2) ^ 2 +
        3 / 17 * (1 - (r t) ^ 2) - 1 / 221) * selfNHRBV (r t) ∂ν) =
      14488230723 / 872415232000 * Real.pi := by
  intro ν r
  let c : ℕ → ℝ
    | 1 => 1089516 / 5525
    | 3 => -188306974 / 138125
    | 5 => 7748807289 / 2210000
    | 7 => -8987746971 / 2210000
    | 9 => 32590973413 / 17680000
    | 11 => 16428753 / 160000
    | 13 => -34886307 / 160000
    | 15 => -11781 / 16000
    | _ => 0
  refine self_my_integral a ha (fun r =>
    r * ((1 - r ^ 2) ^ 3 - 15 / 17 * (1 - r ^ 2) ^ 2 +
        3 / 17 * (1 - r ^ 2) - 1 / 221) * selfNHRBV r) 16 c _ ?_ ?_
  · intro x
    norm_num [sum_range_succ, c, selfNHRBV]
    ring
  · norm_num [sum_range_succ, c, selfWRMoment]
    ring

private theorem nh_rbv_square (a : 𝔼) (ha : ‖a‖ = 1) :
    let ν := (μ).map (fun ξ : 𝕊 => (⟪(ξ : 𝔼), a⟫ : ℝ))
    let r := fun t : ℝ => Real.sqrt (1 - t ^ 2)
    (∫ t, selfNHRBV (r t) ^ 2 ∂ν) =
      319354063861089011 / 22822800000000 := by
  intro ν r
  let c : ℕ → ℝ
    | 0 => 74190319641 / 160000
    | 2 => -30246168892317 / 16000000
    | 4 => 15480116577926329 / 6400000000
    | 6 => -4505441646639429 / 6400000000
    | 8 => -489554051159859 / 1024000000
    | 10 => 2005039881224541 / 12800000000
    | 12 => 1248144749290629 / 25600000000
    | 14 => 413934706647 / 1280000000
    | 16 => 138791961 / 256000000
    | _ => 0
  refine self_my_integral a ha (fun r =>
    selfNHRBV r ^ 2) 17 c _ ?_ ?_
  · intro x
    norm_num [sum_range_succ, c, selfNHRBV]
    ring
  · norm_num [sum_range_succ, c, selfWRMoment]

/-- The monic projections and squared mass of RBV. -/
theorem self_nh_raw_rbv (a : 𝔼) (ha : ‖a‖ = 1) :
    let ν := (μ).map (fun ξ : 𝕊 => (⟪(ξ : 𝔼), a⟫ : ℝ))
    selfNHRaw ν selfNHRBV
      (-6915865263 / 262144000 * Real.pi)
      (64396092469 / 25165824000 * Real.pi)
      (37905837159 / 119957094400 * Real.pi)
      (14488230723 / 872415232000 * Real.pi)
      (319354063861089011 / 22822800000000) := by
  intro ν
  exact ⟨nh_rbv_one a ha, nh_rbv_three a ha, nh_rbv_five a ha,
    nh_rbv_seven a ha, nh_rbv_square a ha⟩

end HarmonicMap
