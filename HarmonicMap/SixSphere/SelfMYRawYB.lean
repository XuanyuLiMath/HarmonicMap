module

public import HarmonicMap.SixSphere.SelfMYIntegral
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Raw radial moments of YB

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

private theorem my_yb_zero (a : 𝔼) (ha : ‖a‖ = 1) :
    let ν := (μ).map (fun ξ : 𝕊 => (⟪(ξ : 𝔼), a⟫ : ℝ))
    let r := fun t : ℝ => Real.sqrt (1 - t ^ 2)
    (∫ t, selfMYYB (r t) ∂ν) =
      -168 / 25 := by
  intro ν r
  let c : ℕ → ℝ
    | 0 => 3072 / 25
    | 2 => 684 / 5
    | 4 => -324
    | _ => 0
  refine self_my_integral a ha (fun r =>
    selfMYYB r) 5 c _ ?_ ?_
  · intro x
    norm_num [sum_range_succ, c, selfMYYB]
    ring
  · norm_num [sum_range_succ, c, selfWRMoment]

private theorem my_yb_two (a : 𝔼) (ha : ‖a‖ = 1) :
    let ν := (μ).map (fun ξ : 𝕊 => (⟪(ξ : 𝔼), a⟫ : ℝ))
    let r := fun t : ℝ => Real.sqrt (1 - t ^ 2)
    (∫ t, (1 - (r t) ^ 2 - 1 / 7) * selfMYYB (r t) ∂ν) =
      3504 / 385 := by
  intro ν r
  let c : ℕ → ℝ
    | 0 => 18432 / 175
    | 2 => -984 / 175
    | 4 => -14508 / 35
    | 6 => 324
    | _ => 0
  refine self_my_integral a ha (fun r =>
    (1 - r ^ 2 - 1 / 7) * selfMYYB r) 7 c _ ?_ ?_
  · intro x
    norm_num [sum_range_succ, c, selfMYYB]
    ring
  · norm_num [sum_range_succ, c, selfWRMoment]

private theorem my_yb_four (a : 𝔼) (ha : ‖a‖ = 1) :
    let ν := (μ).map (fun ξ : 𝕊 => (⟪(ξ : 𝔼), a⟫ : ℝ))
    let r := fun t : ℝ => Real.sqrt (1 - t ^ 2)
    (∫ t, ((1 - (r t) ^ 2) ^ 2 - 6 / 11 * (1 - (r t) ^ 2) + 1 / 33) * selfMYYB (r t) ∂ν) =
      -4608 / 11011 := by
  intro ν r
  let c : ℕ → ℝ
    | 0 => 16384 / 275
    | 2 => -30912 / 275
    | 4 => -64128 / 275
    | 6 => 33444 / 55
    | 8 => -324
    | _ => 0
  refine self_my_integral a ha (fun r =>
    ((1 - r ^ 2) ^ 2 - 6 / 11 * (1 - r ^ 2) + 1 / 33) * selfMYYB r) 9 c _ ?_ ?_
  · intro x
    norm_num [sum_range_succ, c, selfMYYB]
    ring
  · norm_num [sum_range_succ, c, selfWRMoment]

private theorem my_yb_square (a : 𝔼) (ha : ‖a‖ = 1) :
    let ν := (μ).map (fun ξ : 𝕊 => (⟪(ξ : 𝔼), a⟫ : ℝ))
    let r := fun t : ℝ => Real.sqrt (1 - t ^ 2)
    (∫ t, selfMYYB (r t) ^ 2 ∂ν) =
      2017569024 / 625625 := by
  intro ν r
  let c : ℕ → ℝ
    | 0 => 9437184 / 625
    | 2 => 4202496 / 125
    | 4 => -60912
    | 6 => -443232 / 5
    | 8 => 104976
    | _ => 0
  refine self_my_integral a ha (fun r =>
    selfMYYB r ^ 2) 9 c _ ?_ ?_
  · intro x
    norm_num [sum_range_succ, c, selfMYYB]
    ring
  · norm_num [sum_range_succ, c, selfWRMoment]

/-- Three signed monic projections and full squared mass of YB. -/
theorem self_my_raw_yb (a : 𝔼) (ha : ‖a‖ = 1) :
    let ν := (μ).map (fun ξ : 𝕊 => (⟪(ξ : 𝔼), a⟫ : ℝ))
    selfMYRaw ν selfMYYB
      (-168 / 25)
      (3504 / 385)
      (-4608 / 11011)
      (2017569024 / 625625) := by
  intro ν
  exact ⟨my_yb_zero a ha, my_yb_two a ha,
    my_yb_four a ha, my_yb_square a ha⟩

end HarmonicMap
