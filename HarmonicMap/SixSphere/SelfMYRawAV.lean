module

public import HarmonicMap.SixSphere.SelfMYIntegral
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Raw radial moments of AV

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

private theorem my_av_zero (a : 𝔼) (ha : ‖a‖ = 1) :
    let ν := (μ).map (fun ξ : 𝕊 => (⟪(ξ : 𝔼), a⟫ : ℝ))
    let r := fun t : ℝ => Real.sqrt (1 - t ^ 2)
    (∫ t, selfMYAV (r t) ∂ν) =
      -8074084282399 / 48048000000 + 102989161973925579 / 838860800000000 * Real.pi := by
  intro ν r
  let c : ℕ → ℝ
    | 0 => 52676 / 625
    | 1 => 224851999 / 500000
    | 2 => -1489370861 / 6400000
    | 3 => -4636374657 / 128000000
    | 4 => -2202425191 / 32000000
    | 5 => 3664818571 / 3200000000
    | 6 => -18454299 / 32000000
    | 7 => 3307354539 / 16000000000
    | 8 => -162129 / 6400000
    | 9 => 67467917 / 16000000000
    | 11 => 104907 / 8000000000
    | _ => 0
  refine self_my_integral a ha (fun r =>
    selfMYAV r) 12 c _ ?_ ?_
  · intro x
    norm_num [sum_range_succ, c, selfMYAV]
    ring
  · norm_num [sum_range_succ, c, selfWRMoment]
    ring

private theorem my_av_two (a : 𝔼) (ha : ‖a‖ = 1) :
    let ν := (μ).map (fun ξ : 𝕊 => (⟪(ξ : 𝔼), a⟫ : ℝ))
    let r := fun t : ℝ => Real.sqrt (1 - t ^ 2)
    (∫ t, (1 - (r t) ^ 2 - 1 / 7) * selfMYAV (r t) ∂ν) =
      46292156431 / 5096000000 - 5794627685533527 / 2936012800000000 * Real.pi := by
  intro ν r
  let c : ℕ → ℝ
    | 0 => 316056 / 4375
    | 1 => 674555997 / 1750000
    | 2 => -6356020423 / 22400000
    | 3 => -8615060603 / 17920000
    | 4 => 38913428989 / 224000000
    | 5 => 833354476401 / 22400000000
    | 6 => 15306250543 / 224000000
    | 7 => -108424522751 / 112000000000
    | 8 => 124316223 / 224000000
    | 9 => -22746674271 / 112000000000
    | 10 => 162129 / 6400000
    | 11 => -94203307 / 22400000000
    | 13 => -104907 / 8000000000
    | _ => 0
  refine self_my_integral a ha (fun r =>
    (1 - r ^ 2 - 1 / 7) * selfMYAV r) 14 c _ ?_ ?_
  · intro x
    norm_num [sum_range_succ, c, selfMYAV]
    ring
  · norm_num [sum_range_succ, c, selfWRMoment]
    ring

private theorem my_av_four (a : 𝔼) (ha : ‖a‖ = 1) :
    let ν := (μ).map (fun ξ : 𝕊 => (⟪(ξ : 𝔼), a⟫ : ℝ))
    let r := fun t : ℝ => Real.sqrt (1 - t ^ 2)
    (∫ t, ((1 - (r t) ^ 2) ^ 2 - 6 / 11 * (1 - (r t) ^ 2) + 1 / 33) * selfMYAV (r t) ∂ν) =
      -15675683 / 173250000 - 4134789050329519 / 73819750400000000 * Real.pi := by
  intro ν r
  let c : ℕ → ℝ
    | 0 => 842816 / 20625
    | 1 => 224851999 / 1031250
    | 2 => -3107577581 / 13200000
    | 3 => -59107569963 / 88000000
    | 4 => 6425180831 / 16500000
    | 5 => 1659719652323 / 3300000000
    | 6 => -46775017227 / 352000000
    | 7 => -6650561414847 / 176000000000
    | 8 => -23935731757 / 352000000
    | 9 => 89404306603 / 105600000000
    | 10 => -17275179 / 32000000
    | 11 => 641864223 / 3200000000
    | 12 => -162129 / 6400000
    | 13 => 67162733 / 16000000000
    | 15 => 104907 / 8000000000
    | _ => 0
  refine self_my_integral a ha (fun r =>
    ((1 - r ^ 2) ^ 2 - 6 / 11 * (1 - r ^ 2) + 1 / 33) * selfMYAV r) 16 c _ ?_ ?_
  · intro x
    norm_num [sum_range_succ, c, selfMYAV]
    ring
  · norm_num [sum_range_succ, c, selfWRMoment]
    ring

private theorem my_av_square (a : 𝔼) (ha : ‖a‖ = 1) :
    let ν := (μ).map (fun ξ : 𝕊 => (⟪(ξ : 𝔼), a⟫ : ℝ))
    let r := fun t : ℝ => Real.sqrt (1 - t ^ 2)
    (∫ t, selfMYAV (r t) ^ 2 ∂ν) =
      732798903651909592639478267149 / 4037880000000000000000000 -
        14627573015263232149377512691 / 343597383680000000000000 * Real.pi := by
  intro ν r
  let c : ℕ → ℝ
    | 0 => 2774760976 / 390625
    | 1 => 2961075974831 / 39062500
    | 2 => 40751659020041501 / 250000000000
    | 3 => -344657042205486419 / 1600000000000
    | 4 => 10215768713658295649 / 1024000000000000
    | 5 => -91854476108790994911 / 2048000000000000
    | 6 => 14040403092370692250873 / 409600000000000000
    | 7 => 10160881122585269749 / 2560000000000000
    | 8 => 5226577988396259701281 / 1024000000000000000
    | 9 => -2397701744000027397 / 10240000000000000
    | 10 => 832544869428357153291 / 10240000000000000000
    | 11 => -3827205188218335427 / 128000000000000000
    | 12 => 25596475370551255611 / 6400000000000000000
    | 13 => -226044738088401053 / 256000000000000000
    | 14 => 20647919326683319091 / 256000000000000000000
    | 15 => -68566612070583 / 4000000000000000
    | 16 => 309128137248229233 / 128000000000000000000
    | 17 => -58564499866851 / 256000000000000000
    | 18 => 5939778394810381 / 256000000000000000000
    | 19 => -17008467003 / 25600000000000000
    | 20 => 7077856768719 / 64000000000000000000
    | 22 => 11005478649 / 64000000000000000000
    | _ => 0
  refine self_my_integral a ha (fun r =>
    selfMYAV r ^ 2) 23 c _ ?_ ?_
  · intro x
    norm_num [sum_range_succ, c, selfMYAV]
    ring
  · norm_num [sum_range_succ, c, selfWRMoment]
    ring

/-- Three signed monic projections and full squared mass of AV. -/
theorem self_my_raw_av (a : 𝔼) (ha : ‖a‖ = 1) :
    let ν := (μ).map (fun ξ : 𝕊 => (⟪(ξ : 𝔼), a⟫ : ℝ))
    selfMYRaw ν selfMYAV
      (-8074084282399 / 48048000000 + 102989161973925579 / 838860800000000 * Real.pi)
      (46292156431 / 5096000000 - 5794627685533527 / 2936012800000000 * Real.pi)
      (-15675683 / 173250000 - 4134789050329519 / 73819750400000000 * Real.pi)
      (732798903651909592639478267149 / 4037880000000000000000000 -
        14627573015263232149377512691 / 343597383680000000000000 * Real.pi) := by
  intro ν
  exact ⟨my_av_zero a ha, my_av_two a ha,
    my_av_four a ha, my_av_square a ha⟩

end HarmonicMap
