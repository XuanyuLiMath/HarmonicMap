module

public import HarmonicMap.SixSphere.SelfMYIntegral
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Raw radial moments of HV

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

private theorem my_hv_zero (a : 𝔼) (ha : ‖a‖ = 1) :
    let ν := (μ).map (fun ξ : 𝕊 => (⟪(ξ : 𝔼), a⟫ : ℝ))
    let r := fun t : ℝ => Real.sqrt (1 - t ^ 2)
    (∫ t, selfMYHV (r t) ∂ν) =
      339791 / 42000 := by
  intro ν r
  let c : ℕ → ℝ
    | 0 => 312 / 5
    | 2 => 9027 / 800
    | 4 => -334883 / 4000
    | 6 => -561 / 2000
    | _ => 0
  refine self_my_integral a ha (fun r =>
    selfMYHV r) 7 c _ ?_ ?_
  · intro x
    norm_num [sum_range_succ, c, selfMYHV]
    ring
  · norm_num [sum_range_succ, c, selfWRMoment]

private theorem my_hv_two (a : 𝔼) (ha : ‖a‖ = 1) :
    let ν := (μ).map (fun ξ : 𝕊 => (⟪(ξ : 𝔼), a⟫ : ℝ))
    let r := fun t : ℝ => Real.sqrt (1 - t ^ 2)
    (∫ t, (1 - (r t) ^ 2 - 1 / 7) * selfMYHV (r t) ∂ν) =
      63470639 / 21021000 := by
  intro ν r
  let c : ℕ → ℝ
    | 0 => 1872 / 35
    | 2 => -147639 / 2800
    | 4 => -2325243 / 28000
    | 6 => 2337449 / 28000
    | 8 => 561 / 2000
    | _ => 0
  refine self_my_integral a ha (fun r =>
    (1 - r ^ 2 - 1 / 7) * selfMYHV r) 9 c _ ?_ ?_
  · intro x
    norm_num [sum_range_succ, c, selfMYHV]
    ring
  · norm_num [sum_range_succ, c, selfWRMoment]

private theorem my_hv_four (a : 𝔼) (ha : ‖a‖ = 1) :
    let ν := (μ).map (fun ξ : 𝕊 => (⟪(ξ : 𝔼), a⟫ : ℝ))
    let r := fun t : ℝ => Real.sqrt (1 - t ^ 2)
    (∫ t, ((1 - (r t) ^ 2) ^ 2 - 6 / 11 * (1 - (r t) ^ 2) + 1 / 33) * selfMYHV (r t) ∂ν) =
      -192644 / 1769625 := by
  intro ν r
  let c : ℕ → ℝ
    | 0 => 1664 / 55
    | 2 => -46911 / 550
    | 4 => 22256 / 4125
    | 6 => 5848629 / 44000
    | 8 => -333251 / 4000
    | 10 => -561 / 2000
    | _ => 0
  refine self_my_integral a ha (fun r =>
    ((1 - r ^ 2) ^ 2 - 6 / 11 * (1 - r ^ 2) + 1 / 33) * selfMYHV r) 11 c _ ?_ ?_
  · intro x
    norm_num [sum_range_succ, c, selfMYHV]
    ring
  · norm_num [sum_range_succ, c, selfWRMoment]

private theorem my_hv_square (a : 𝔼) (ha : ‖a‖ = 1) :
    let ν := (μ).map (fun ξ : 𝕊 => (⟪(ξ : 𝔼), a⟫ : ℝ))
    let r := fun t : ℝ => Real.sqrt (1 - t ^ 2)
    (∫ t, selfMYHV (r t) ^ 2 ∂ν) =
      410076799921 / 1001000000 := by
  intro ν r
  let c : ℕ → ℝ
    | 0 => 97344 / 25
    | 2 => 352053 / 250
    | 4 => -1321091403 / 128000
    | 6 => -3078999081 / 1600000
    | 8 => 112045340749 / 16000000
    | 10 => 187869363 / 4000000
    | 12 => 314721 / 4000000
    | _ => 0
  refine self_my_integral a ha (fun r =>
    selfMYHV r ^ 2) 13 c _ ?_ ?_
  · intro x
    norm_num [sum_range_succ, c, selfMYHV]
    ring
  · norm_num [sum_range_succ, c, selfWRMoment]

/-- Three signed monic projections and full squared mass of HV. -/
theorem self_my_raw_hv (a : 𝔼) (ha : ‖a‖ = 1) :
    let ν := (μ).map (fun ξ : 𝕊 => (⟪(ξ : 𝔼), a⟫ : ℝ))
    selfMYRaw ν selfMYHV
      (339791 / 42000)
      (63470639 / 21021000)
      (-192644 / 1769625)
      (410076799921 / 1001000000) := by
  intro ν
  exact ⟨my_hv_zero a ha, my_hv_two a ha,
    my_hv_four a ha, my_hv_square a ha⟩

end HarmonicMap
