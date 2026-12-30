module

public import HarmonicMap.SixSphere.SelfMYIntegral
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Raw radial moments of HB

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

private theorem my_hb_zero (a : 𝔼) (ha : ‖a‖ = 1) :
    let ν := (μ).map (fun ξ : 𝕊 => (⟪(ξ : 𝔼), a⟫ : ℝ))
    let r := fun t : ℝ => Real.sqrt (1 - t ^ 2)
    (∫ t, selfMYHB (r t) ∂ν) =
      -3314033 / 420000 := by
  intro ν r
  let c : ℕ → ℝ
    | 0 => 96891 / 400
    | 2 => -967479 / 40000
    | 4 => -6028787 / 20000
    | 6 => 16269 / 40000
    | _ => 0
  refine self_my_integral a ha (fun r =>
    selfMYHB r) 7 c _ ?_ ?_
  · intro x
    norm_num [sum_range_succ, c, selfMYHB]
    ring
  · norm_num [sum_range_succ, c, selfWRMoment]

private theorem my_hb_two (a : 𝔼) (ha : ‖a‖ = 1) :
    let ν := (μ).map (fun ξ : 𝕊 => (⟪(ξ : 𝔼), a⟫ : ℝ))
    let r := fun t : ℝ => Real.sqrt (1 - t ^ 2)
    (∫ t, (1 - (r t) ^ 2 - 1 / 7) * selfMYHB (r t) ∂ν) =
      2642420329 / 210210000 := by
  intro ν r
  let c : ℕ → ℝ
    | 0 => 290673 / 1400
    | 2 => -36814287 / 140000
    | 4 => -65573091 / 280000
    | 6 => 10562579 / 35000
    | 8 => -16269 / 40000
    | _ => 0
  refine self_my_integral a ha (fun r =>
    (1 - r ^ 2 - 1 / 7) * selfMYHB r) 9 c _ ?_ ?_
  · intro x
    norm_num [sum_range_succ, c, selfMYHB]
    ring
  · norm_num [sum_range_succ, c, selfWRMoment]

private theorem my_hb_four (a : 𝔼) (ha : ‖a‖ = 1) :
    let ν := (μ).map (fun ξ : 𝕊 => (⟪(ξ : 𝔼), a⟫ : ℝ))
    let r := fun t : ℝ => Real.sqrt (1 - t ^ 2)
    (∫ t, ((1 - (r t) ^ 2) ^ 2 - 6 / 11 * (1 - (r t) ^ 2) + 1 / 33) * selfMYHB (r t) ∂ν) =
      -24050072 / 61936875 := by
  intro ν r
  let c : ℕ → ℝ
    | 0 => 32297 / 275
    | 2 => -10011593 / 27500
    | 4 => 43314527 / 330000
    | 6 => 182365683 / 440000
    | 8 => -6040619 / 20000
    | 10 => 16269 / 40000
    | _ => 0
  refine self_my_integral a ha (fun r =>
    ((1 - r ^ 2) ^ 2 - 6 / 11 * (1 - r ^ 2) + 1 / 33) * selfMYHB r) 11 c _ ?_ ?_
  · intro x
    norm_num [sum_range_succ, c, selfMYHB]
    ring
  · norm_num [sum_range_succ, c, selfWRMoment]

private theorem my_hb_square (a : 𝔼) (ha : ‖a‖ = 1) :
    let ν := (μ).map (fun ξ : 𝕊 => (⟪(ξ : 𝔼), a⟫ : ℝ))
    let r := fun t : ℝ => Real.sqrt (1 - t ^ 2)
    (∫ t, selfMYHB (r t) ^ 2 ∂ν) =
      119840286084553 / 20020000000 := by
  intro ν r
  let c : ℕ → ℝ
    | 0 => 9387865881 / 160000
    | 2 => -93740007789 / 8000000
    | 4 => -232718064871359 / 1600000000
    | 6 => 5911540801923 / 400000000
    | 8 => 72676805466887 / 800000000
    | 10 => -98082335703 / 400000000
    | 12 => 264680361 / 1600000000
    | _ => 0
  refine self_my_integral a ha (fun r =>
    selfMYHB r ^ 2) 13 c _ ?_ ?_
  · intro x
    norm_num [sum_range_succ, c, selfMYHB]
    ring
  · norm_num [sum_range_succ, c, selfWRMoment]

/-- Three signed monic projections and full squared mass of HB. -/
theorem self_my_raw_hb (a : 𝔼) (ha : ‖a‖ = 1) :
    let ν := (μ).map (fun ξ : 𝕊 => (⟪(ξ : 𝔼), a⟫ : ℝ))
    selfMYRaw ν selfMYHB
      (-3314033 / 420000)
      (2642420329 / 210210000)
      (-24050072 / 61936875)
      (119840286084553 / 20020000000) := by
  intro ν
  exact ⟨my_hb_zero a ha, my_hb_two a ha,
    my_hb_four a ha, my_hb_square a ha⟩

end HarmonicMap
