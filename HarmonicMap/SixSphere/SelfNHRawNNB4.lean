module

public import HarmonicMap.SixSphere.SelfMYIntegral
public import HarmonicMap.Defs.SelfNHProfiles
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Raw radial moments of NNB4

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

private theorem nh_nnb4_one (a : 𝔼) (ha : ‖a‖ = 1) :
    let ν := (μ).map (fun ξ : 𝕊 => (⟪(ξ : 𝔼), a⟫ : ℝ))
    let r := fun t : ℝ => Real.sqrt (1 - t ^ 2)
    (∫ t, (r t) * selfNHNNB4 (r t) ∂ν) =
      5032 / 825825 - 10335262681 / 46137344000 * Real.pi := by
  intro ν r
  let c : ℕ → ℝ
    | 1 => 115891 / 825
    | 2 => -629 / 25
    | 3 => -42554779 / 82500
    | 4 => 21386 / 275
    | 5 => 149469527 / 330000
    | 6 => -258519 / 4400
    | 7 => 72785683 / 440000
    | 8 => 1887 / 400
    | 9 => -4960619 / 20000
    | 11 => 16269 / 40000
    | _ => 0
  refine self_my_integral a ha (fun r =>
    r * selfNHNNB4 r) 12 c _ ?_ ?_
  · intro x
    norm_num [sum_range_succ, c, selfNHNNB4]
    ring
  · norm_num [sum_range_succ, c, selfWRMoment]
    ring

private theorem nh_nnb4_three (a : 𝔼) (ha : ‖a‖ = 1) :
    let ν := (μ).map (fun ξ : 𝕊 => (⟪(ξ : 𝔼), a⟫ : ℝ))
    let r := fun t : ℝ => Real.sqrt (1 - t ^ 2)
    (∫ t, (r t) * ((1 - (r t) ^ 2) - 1 / 9) * selfNHNNB4 (r t) ∂ν) =
      447848 / 7432425 + 94165134941 / 830472192000 * Real.pi := by
  intro ν r
  let c : ℕ → ℝ
    | 1 => 927128 / 7425
    | 2 => -5032 / 225
    | 3 => -111185033 / 185625
    | 4 => 233359 / 2475
    | 5 => 136386413 / 148500
    | 6 => -19499 / 150
    | 7 => -60567443 / 198000
    | 8 => 830909 / 13200
    | 9 => -1528140091 / 3960000
    | 10 => -1887 / 400
    | 11 => 14903549 / 60000
    | 13 => -16269 / 40000
    | _ => 0
  refine self_my_integral a ha (fun r =>
    r * ((1 - r ^ 2) - 1 / 9) * selfNHNNB4 r) 14 c _ ?_ ?_
  · intro x
    norm_num [sum_range_succ, c, selfNHNNB4]
    ring
  · norm_num [sum_range_succ, c, selfWRMoment]
    ring

private theorem nh_nnb4_five (a : 𝔼) (ha : ‖a‖ = 1) :
    let ν := (μ).map (fun ξ : 𝕊 => (⟪(ξ : 𝔼), a⟫ : ℝ))
    let r := fun t : ℝ => Real.sqrt (1 - t ^ 2)
    (∫ t, (r t) * ((1 - (r t) ^ 2) ^ 2 - 6 / 13 * (1 - (r t) ^ 2) + 3 / 143) *
      selfNHNNB4 (r t) ∂ν) =
      -1144336 / 39364325 + 209861302811 / 10556224307200 * Real.pi := by
  intro ν r
  let c : ℕ → ℝ
    | 1 => 1854256 / 23595
    | 2 => -10064 / 715
    | 3 => -99233072 / 196625
    | 4 => 646612 / 7865
    | 5 => 700434161 / 589875
    | 6 => -6986932 / 39325
    | 7 => -13214372137 / 11797500
    | 8 => 222037 / 1300
    | 9 => 128022163 / 2145000
    | 10 => -3775887 / 57200
    | 11 => 3130187759 / 5720000
    | 12 => 1887 / 400
    | 13 => -64650737 / 260000
    | 15 => 16269 / 40000
    | _ => 0
  refine self_my_integral a ha (fun r =>
    r * ((1 - r ^ 2) ^ 2 - 6 / 13 * (1 - r ^ 2) + 3 / 143) *
      selfNHNNB4 r) 16 c _ ?_ ?_
  · intro x
    norm_num [sum_range_succ, c, selfNHNNB4]
    ring
  · norm_num [sum_range_succ, c, selfWRMoment]
    ring

private theorem nh_nnb4_seven (a : 𝔼) (ha : ‖a‖ = 1) :
    let ν := (μ).map (fun ξ : 𝕊 => (⟪(ξ : 𝔼), a⟫ : ℝ))
    let r := fun t : ℝ => Real.sqrt (1 - t ^ 2)
    (∫ t, (r t) * ((1 - (r t) ^ 2) ^ 3 - 15 / 17 * (1 - (r t) ^ 2) ^ 2 +
        3 / 17 * (1 - (r t) ^ 2) - 1 / 221) * selfNHNNB4 (r t) ∂ν) =
      -14208 / 105079975 + 1292269255169 / 163141648384000 * Real.pi := by
  intro ν r
  let c : ℕ → ℝ
    | 1 => 7417024 / 182325
    | 2 => -2368 / 325
    | 3 => -1584826264 / 4558125
    | 4 => 207496 / 3575
    | 5 => 1054615114 / 911625
    | 6 => -25752 / 143
    | 7 => -16631011291 / 9116250
    | 8 => 1960223 / 7150
    | 9 => 42649949893 / 36465000
    | 10 => -229733 / 1100
    | 11 => 1806086591 / 7293000
    | 12 => 12099 / 176
    | 13 => -8272739 / 11968
    | 14 => -1887 / 400
    | 15 => 995569 / 4000
    | 17 => -16269 / 40000
    | _ => 0
  refine self_my_integral a ha (fun r =>
    r * ((1 - r ^ 2) ^ 3 - 15 / 17 * (1 - r ^ 2) ^ 2 +
        3 / 17 * (1 - r ^ 2) - 1 / 221) * selfNHNNB4 r) 18 c _ ?_ ?_
  · intro x
    norm_num [sum_range_succ, c, selfNHNNB4]
    ring
  · norm_num [sum_range_succ, c, selfWRMoment]
    ring

private theorem nh_nnb4_square (a : 𝔼) (ha : ‖a‖ = 1) :
    let ν := (μ).map (fun ξ : 𝕊 => (⟪(ξ : 𝔼), a⟫ : ℝ))
    let r := fun t : ℝ => Real.sqrt (1 - t ^ 2)
    (∫ t, selfNHNNB4 (r t) ^ 2 ∂ν) =
      57604933125538226 / 1437903263671875 - 366724804579043 / 324806901760000 * Real.pi := by
  intro ν r
  let c : ℕ → ℝ
    | 0 => 13430723881 / 680625
    | 1 => -145790878 / 20625
    | 2 => -4910173240639 / 34031250
    | 3 => 180760336167 / 3781250
    | 4 => 2650383311296691 / 6806250000
    | 5 => -2711743153907 / 22687500
    | 6 => -2802715849337779 / 6806250000
    | 7 => 11258591328329 / 90750000
    | 8 => -4852709802213413 / 108900000000
    | 9 => -87476784281 / 4400000
    | 10 => 29768054866554979 / 72600000000
    | 11 => -52042479704129 / 968000000
    | 12 => -115169597823961973 / 580800000000
    | 13 => 2707741971687 / 88000000
    | 14 => -71868594876087 / 880000000
    | 15 => -19103725707 / 8000000
    | 16 => 49323131751479 / 800000000
    | 17 => 30699603 / 8000000
    | 18 => -80704310511 / 400000000
    | 20 => 264680361 / 1600000000
    | _ => 0
  refine self_my_integral a ha (fun r =>
    selfNHNNB4 r ^ 2) 21 c _ ?_ ?_
  · intro x
    norm_num [sum_range_succ, c, selfNHNNB4]
    ring
  · norm_num [sum_range_succ, c, selfWRMoment]
    ring

/-- The monic projections and squared mass of NNB4. -/
theorem self_nh_raw_nnb4 (a : 𝔼) (ha : ‖a‖ = 1) :
    let ν := (μ).map (fun ξ : 𝕊 => (⟪(ξ : 𝔼), a⟫ : ℝ))
    selfNHRaw ν selfNHNNB4
      (5032 / 825825 - 10335262681 / 46137344000 * Real.pi)
      (447848 / 7432425 + 94165134941 / 830472192000 * Real.pi)
      (-1144336 / 39364325 + 209861302811 / 10556224307200 * Real.pi)
      (-14208 / 105079975 + 1292269255169 / 163141648384000 * Real.pi)
      (57604933125538226 / 1437903263671875 - 366724804579043 / 324806901760000 * Real.pi) := by
  intro ν
  exact ⟨nh_nnb4_one a ha, nh_nnb4_three a ha, nh_nnb4_five a ha,
    nh_nnb4_seven a ha, nh_nnb4_square a ha⟩

end HarmonicMap
