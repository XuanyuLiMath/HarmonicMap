module

public import HarmonicMap.SixSphere.SelfMYIntegral
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Raw radial moments of NB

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

private theorem my_nb_zero (a : 𝔼) (ha : ‖a‖ = 1) :
    let ν := (μ).map (fun ξ : 𝕊 => (⟪(ξ : 𝔼), a⟫ : ℝ))
    let r := fun t : ℝ => Real.sqrt (1 - t ^ 2)
    (∫ t, selfMYNB (r t) ∂ν) =
      10419273931697 / 96096000000 - 10622221525409001 / 3355443200000000 * Real.pi := by
  intro ν r
  let c : ℕ → ℝ
    | 0 => 9246769 / 20000
    | 1 => -69168001531 / 64000000
    | 2 => -7157135537 / 64000000
    | 3 => 7930453809399 / 6400000000
    | 4 => -21700644151 / 64000000
    | 5 => -19059559061 / 1000000000
    | 6 => 5289873 / 12800000
    | 7 => 113886247 / 128000000
    | 8 => -352869 / 64000000
    | 9 => 833930801 / 8000000000
    | 11 => 3042303 / 32000000000
    | _ => 0
  refine self_my_integral a ha (fun r =>
    selfMYNB r) 12 c _ ?_ ?_
  · intro x
    norm_num [sum_range_succ, c, selfMYNB]
    ring
  · norm_num [sum_range_succ, c, selfWRMoment]
    ring

private theorem my_nb_two (a : 𝔼) (ha : ‖a‖ = 1) :
    let ν := (μ).map (fun ξ : 𝕊 => (⟪(ξ : 𝔼), a⟫ : ℝ))
    let r := fun t : ℝ => Real.sqrt (1 - t ^ 2)
    (∫ t, (1 - (r t) ^ 2 - 1 / 7) * selfMYNB (r t) ∂ν) =
      5530946852063 / 336336000000 - 362319699069714189 / 46976204800000000 * Real.pi := by
  intro ν r
  let c : ℕ → ℝ
    | 0 => 3962901 / 10000
    | 1 => -207504004593 / 224000000
    | 2 => -125035219411 / 224000000
    | 3 => 48000161964047 / 22400000000
    | 4 => -80103916147 / 448000000
    | 5 => -281225318668677 / 224000000000
    | 6 => 152063205247 / 448000000
    | 7 => 1110042650041 / 56000000000
    | 8 => -187262769 / 448000000
    | 9 => -89643296513 / 112000000000
    | 10 => 352869 / 64000000
    | 11 => -2333180861 / 22400000000
    | 13 => -3042303 / 32000000000
    | _ => 0
  refine self_my_integral a ha (fun r =>
    (1 - r ^ 2 - 1 / 7) * selfMYNB r) 14 c _ ?_ ?_
  · intro x
    norm_num [sum_range_succ, c, selfMYNB]
    ring
  · norm_num [sum_range_succ, c, selfWRMoment]
    ring

private theorem my_nb_four (a : 𝔼) (ha : ‖a‖ = 1) :
    let ν := (μ).map (fun ξ : 𝕊 => (⟪(ξ : 𝔼), a⟫ : ℝ))
    let r := fun t : ℝ => Real.sqrt (1 - t ^ 2)
    (∫ t, ((1 - (r t) ^ 2) ^ 2 - 6 / 11 * (1 - (r t) ^ 2) + 1 / 33) * selfMYNB (r t) ∂ν) =
      -21648741757 / 49549500000 + 103261013997543539 / 295279001600000000 * Real.pi := by
  intro ν r
  let c : ℕ → ℝ
    | 0 => 9246769 / 41250
    | 1 => -69168001531 / 132000000
    | 2 => -95926117937 / 132000000
    | 3 => 9560284756233 / 4400000000
    | 4 => 3039971893 / 6600000
    | 5 => -763584858439123 / 264000000000
    | 6 => 268622878789 / 704000000
    | 7 => 1338255906256531 / 1056000000000
    | 8 => -239132157469 / 704000000
    | 9 => -167501232509 / 8250000000
    | 10 => 26962629 / 64000000
    | 11 => 11810537891 / 16000000000
    | 12 => -352869 / 64000000
    | 13 => 832824509 / 8000000000
    | 15 => 3042303 / 32000000000
    | _ => 0
  refine self_my_integral a ha (fun r =>
    ((1 - r ^ 2) ^ 2 - 6 / 11 * (1 - r ^ 2) + 1 / 33) * selfMYNB r) 16 c _ ?_ ?_
  · intro x
    norm_num [sum_range_succ, c, selfMYNB]
    ring
  · norm_num [sum_range_succ, c, selfWRMoment]
    ring

private theorem my_nb_square (a : 𝔼) (ha : ‖a‖ = 1) :
    let ν := (μ).map (fun ξ : 𝕊 => (⟪(ξ : 𝔼), a⟫ : ℝ))
    let r := fun t : ℝ => Real.sqrt (1 - t ^ 2)
    (∫ t, selfMYNB (r t) ^ 2 ∂ν) =
      111161690221030309719597907547 / 2499640000000000000000000 -
        140812636259227655057496389007 / 13743895347200000000000000 * Real.pi := by
  intro ν r
  let c : ℕ → ℝ
    | 0 => 85502736939361 / 400000000
    | 1 => -639580532348803339 / 640000000000
    | 2 => 4360658010113506644761 / 4096000000000000
    | 3 => 2841639143882633125739 / 2048000000000000
    | 4 => -610183881732244798351419 / 204800000000000000
    | 5 => 89730304321498450349517 / 204800000000000000
    | 6 => 67701478067562518483141681 / 40960000000000000000
    | 7 => -856186862254127554959521 / 1024000000000000000
    | 8 => 420574948436416876786947 / 6400000000000000000
    | 9 => 14191259734049846891877 / 1024000000000000000
    | 10 => 528365644250646566780201 / 256000000000000000000
    | 11 => -671759112356430261533 / 1024000000000000000
    | 12 => 365001946870052938639 / 1600000000000000000
    | 13 => -71440844800825940477 / 1024000000000000000
    | 14 => -1510861388293191535473 / 512000000000000000000
    | 15 => 12161094235884957 / 1024000000000000000
    | 16 => 727603868994299473 / 4000000000000000000
    | 17 => -1096606328784681 / 1024000000000000000
    | 18 => 2825071882289361529 / 256000000000000000000
    | 19 => -1073534417307 / 1024000000000000000
    | 20 => 2537070177674703 / 128000000000000000000
    | 22 => 9255607543809 / 1024000000000000000000
    | _ => 0
  refine self_my_integral a ha (fun r =>
    selfMYNB r ^ 2) 23 c _ ?_ ?_
  · intro x
    norm_num [sum_range_succ, c, selfMYNB]
    ring
  · norm_num [sum_range_succ, c, selfWRMoment]
    ring

/-- Three signed monic projections and full squared mass of NB. -/
theorem self_my_raw_nb (a : 𝔼) (ha : ‖a‖ = 1) :
    let ν := (μ).map (fun ξ : 𝕊 => (⟪(ξ : 𝔼), a⟫ : ℝ))
    selfMYRaw ν selfMYNB
      (10419273931697 / 96096000000 - 10622221525409001 / 3355443200000000 * Real.pi)
      (5530946852063 / 336336000000 - 362319699069714189 / 46976204800000000 * Real.pi)
      (-21648741757 / 49549500000 + 103261013997543539 / 295279001600000000 * Real.pi)
      (111161690221030309719597907547 / 2499640000000000000000000 -
        140812636259227655057496389007 / 13743895347200000000000000 * Real.pi) := by
  intro ν
  exact ⟨my_nb_zero a ha, my_nb_two a ha,
    my_nb_four a ha, my_nb_square a ha⟩

end HarmonicMap
