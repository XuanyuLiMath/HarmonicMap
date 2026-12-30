module

public import HarmonicMap.SixSphere.SelfMYIntegral
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Raw radial moments of YV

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

private theorem my_yv_zero (a : 𝔼) (ha : ‖a‖ = 1) :
    let ν := (μ).map (fun ξ : 𝕊 => (⟪(ξ : 𝔼), a⟫ : ℝ))
    let r := fun t : ℝ => Real.sqrt (1 - t ^ 2)
    (∫ t, selfMYYV (r t) ∂ν) =
      168 / 5 := by
  intro ν r
  let c : ℕ → ℝ
    | 0 => 168 / 5
    | _ => 0
  refine self_my_integral a ha (fun r =>
    selfMYYV r) 1 c _ ?_ ?_
  · intro x
    norm_num [sum_range_succ, c, selfMYYV]
  · norm_num [sum_range_succ, c, selfWRMoment]

private theorem my_yv_two (a : 𝔼) (ha : ‖a‖ = 1) :
    let ν := (μ).map (fun ξ : 𝕊 => (⟪(ξ : 𝔼), a⟫ : ℝ))
    let r := fun t : ℝ => Real.sqrt (1 - t ^ 2)
    (∫ t, (1 - (r t) ^ 2 - 1 / 7) * selfMYYV (r t) ∂ν) =
      0 := by
  intro ν r
  let c : ℕ → ℝ
    | 0 => 144 / 5
    | 2 => -168 / 5
    | _ => 0
  refine self_my_integral a ha (fun r =>
    (1 - r ^ 2 - 1 / 7) * selfMYYV r) 3 c _ ?_ ?_
  · intro x
    norm_num [sum_range_succ, c, selfMYYV]
    ring
  · norm_num [sum_range_succ, c, selfWRMoment]

private theorem my_yv_four (a : 𝔼) (ha : ‖a‖ = 1) :
    let ν := (μ).map (fun ξ : 𝕊 => (⟪(ξ : 𝔼), a⟫ : ℝ))
    let r := fun t : ℝ => Real.sqrt (1 - t ^ 2)
    (∫ t, ((1 - (r t) ^ 2) ^ 2 - 6 / 11 * (1 - (r t) ^ 2) + 1 / 33) * selfMYYV (r t) ∂ν) =
      0 := by
  intro ν r
  let c : ℕ → ℝ
    | 0 => 896 / 55
    | 2 => -2688 / 55
    | 4 => 168 / 5
    | _ => 0
  refine self_my_integral a ha (fun r =>
    ((1 - r ^ 2) ^ 2 - 6 / 11 * (1 - r ^ 2) + 1 / 33) * selfMYYV r) 5 c _ ?_ ?_
  · intro x
    norm_num [sum_range_succ, c, selfMYYV]
    ring
  · norm_num [sum_range_succ, c, selfWRMoment]

private theorem my_yv_square (a : 𝔼) (ha : ‖a‖ = 1) :
    let ν := (μ).map (fun ξ : 𝕊 => (⟪(ξ : 𝔼), a⟫ : ℝ))
    let r := fun t : ℝ => Real.sqrt (1 - t ^ 2)
    (∫ t, selfMYYV (r t) ^ 2 ∂ν) =
      28224 / 25 := by
  intro ν r
  let c : ℕ → ℝ
    | 0 => 28224 / 25
    | _ => 0
  refine self_my_integral a ha (fun r =>
    selfMYYV r ^ 2) 1 c _ ?_ ?_
  · intro x
    norm_num [sum_range_succ, c, selfMYYV]
  · norm_num [sum_range_succ, c, selfWRMoment]

/-- Three signed monic projections and full squared mass of YV. -/
theorem self_my_raw_yv (a : 𝔼) (ha : ‖a‖ = 1) :
    let ν := (μ).map (fun ξ : 𝕊 => (⟪(ξ : 𝔼), a⟫ : ℝ))
    selfMYRaw ν selfMYYV
      (168 / 5)
      (0)
      (0)
      (28224 / 25) := by
  intro ν
  exact ⟨my_yv_zero a ha, my_yv_two a ha,
    my_yv_four a ha, my_yv_square a ha⟩

end HarmonicMap
