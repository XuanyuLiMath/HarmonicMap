module

public import HarmonicMap.SixSphere.SelfMYIntegral
public import HarmonicMap.Defs.SelfNHProfiles
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Raw radial moments of NYB0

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

private theorem nh_nyb0_one (a : 𝔼) (ha : ‖a‖ = 1) :
    let ν := (μ).map (fun ξ : 𝕊 => (⟪(ξ : 𝔼), a⟫ : ℝ))
    let r := fun t : ℝ => Real.sqrt (1 - t ^ 2)
    (∫ t, (r t) * selfNHNYB0 (r t) ∂ν) =
      8177 / 50 + 7761562113 / 131072000 * Real.pi := by
  intro ν r
  let c : ℕ → ℝ
    | 1 => 476891 / 400
    | 2 => 20757 / 100
    | 3 => -46087479 / 40000
    | 4 => -1887 / 100
    | 5 => 451213 / 20000
    | 7 => 16269 / 40000
    | _ => 0
  refine self_my_integral a ha (fun r =>
    r * selfNHNYB0 r) 8 c _ ?_ ?_
  · intro x
    norm_num [sum_range_succ, c, selfNHNYB0]
    ring
  · norm_num [sum_range_succ, c, selfWRMoment]
    ring

private theorem nh_nyb0_three (a : 𝔼) (ha : ‖a‖ = 1) :
    let ν := (μ).map (fun ξ : 𝕊 => (⟪(ξ : 𝔼), a⟫ : ℝ))
    let r := fun t : ℝ => Real.sqrt (1 - t ^ 2)
    (∫ t, (r t) * ((1 - (r t) ^ 2) - 1 / 9) * selfNHNYB0 (r t) ∂ν) =
      5032 / 17325 + 6279636763 / 786432000 * Real.pi := by
  intro ν r
  let c : ℕ → ℝ
    | 1 => 476891 / 450
    | 2 => 13838 / 75
    | 3 => -22163937 / 10000
    | 4 => -67303 / 300
    | 5 => 422006719 / 360000
    | 6 => 1887 / 100
    | 7 => -1331947 / 60000
    | 9 => -16269 / 40000
    | _ => 0
  refine self_my_integral a ha (fun r =>
    r * ((1 - r ^ 2) - 1 / 9) * selfNHNYB0 r) 10 c _ ?_ ?_
  · intro x
    norm_num [sum_range_succ, c, selfNHNYB0]
    ring
  · norm_num [sum_range_succ, c, selfWRMoment]
    ring

private theorem nh_nyb0_five (a : 𝔼) (ha : ‖a‖ = 1) :
    let ν := (μ).map (fun ξ : 𝕊 => (⟪(ξ : 𝔼), a⟫ : ℝ))
    let r := fun t : ℝ => Real.sqrt (1 - t ^ 2)
    (∫ t, (r t) * ((1 - (r t) ^ 2) ^ 2 - 6 / 13 * (1 - (r t) ^ 2) + 3 / 143) *
      selfNHNYB0 (r t) ∂ν) =
      197026337979 / 599785472000 * Real.pi := by
  intro ν r
  let c : ℕ → ℝ
    | 1 => 476891 / 715
    | 2 => 7548 / 65
    | 3 => -44308126 / 17875
    | 4 => -47175 / 143
    | 5 => 425774519 / 143000
    | 6 => 307581 / 1300
    | 7 => -617067427 / 520000
    | 8 => -1887 / 100
    | 9 => 5703079 / 260000
    | 11 => 16269 / 40000
    | _ => 0
  refine self_my_integral a ha (fun r =>
    r * ((1 - r ^ 2) ^ 2 - 6 / 13 * (1 - r ^ 2) + 3 / 143) *
      selfNHNYB0 r) 12 c _ ?_ ?_
  · intro x
    norm_num [sum_range_succ, c, selfNHNYB0]
    ring
  · norm_num [sum_range_succ, c, selfWRMoment]
    ring

private theorem nh_nyb0_seven (a : 𝔼) (ha : ‖a‖ = 1) :
    let ν := (μ).map (fun ξ : 𝕊 => (⟪(ξ : 𝔼), a⟫ : ℝ))
    let r := fun t : ℝ => Real.sqrt (1 - t ^ 2)
    (∫ t, (r t) * ((1 - (r t) ^ 2) ^ 3 - 15 / 17 * (1 - (r t) ^ 2) ^ 2 +
        3 / 17 * (1 - (r t) ^ 2) - 1 / 221) * selfNHNYB0 (r t) ∂ν) =
      2955998859 / 109051904000 * Real.pi := by
  intro ν r
  let c : ℕ → ℝ
    | 1 => 1907564 / 5525
    | 2 => 19536 / 325
    | 3 => -557143683 / 276250
    | 4 => -97014 / 325
    | 5 => 4594443439 / 1105000
    | 6 => 2331 / 5
    | 7 => -4048593371 / 1105000
    | 8 => -24753 / 100
    | 9 => 815584023 / 680000
    | 10 => 1887 / 100
    | 11 => -433987 / 20000
    | 13 => -16269 / 40000
    | _ => 0
  refine self_my_integral a ha (fun r =>
    r * ((1 - r ^ 2) ^ 3 - 15 / 17 * (1 - r ^ 2) ^ 2 +
        3 / 17 * (1 - r ^ 2) - 1 / 221) * selfNHNYB0 r) 14 c _ ?_ ?_
  · intro x
    norm_num [sum_range_succ, c, selfNHNYB0]
    ring
  · norm_num [sum_range_succ, c, selfWRMoment]
    ring

private theorem nh_nyb0_square (a : 𝔼) (ha : ‖a‖ = 1) :
    let ν := (μ).map (fun ξ : 𝕊 => (⟪(ξ : 𝔼), a⟫ : ℝ))
    let r := fun t : ℝ => Real.sqrt (1 - t ^ 2)
    (∫ t, selfNHNYB0 (r t) ^ 2 ∂ν) =
      6882584258805659 / 60060000000 + 60025185476253 / 2621440000 * Real.pi := by
  intro ν r
  let c : ℕ → ℝ
    | 0 => 227425025881 / 160000
    | 1 => 9898826487 / 20000
    | 2 => -21634021508589 / 8000000
    | 3 => -1046627133303 / 2000000
    | 4 => 2197593581208641 / 1600000000
    | 5 => 21139745871 / 400000
    | 6 => -20264911918077 / 400000000
    | 7 => -1365182229 / 2000000
    | 8 => -342610853113 / 800000000
    | 9 => -30699603 / 2000000
    | 10 => 7340784297 / 400000000
    | 12 => 264680361 / 1600000000
    | _ => 0
  refine self_my_integral a ha (fun r =>
    selfNHNYB0 r ^ 2) 13 c _ ?_ ?_
  · intro x
    norm_num [sum_range_succ, c, selfNHNYB0]
    ring
  · norm_num [sum_range_succ, c, selfWRMoment]
    ring

/-- The monic projections and squared mass of NYB0. -/
theorem self_nh_raw_nyb0 (a : 𝔼) (ha : ‖a‖ = 1) :
    let ν := (μ).map (fun ξ : 𝕊 => (⟪(ξ : 𝔼), a⟫ : ℝ))
    selfNHRaw ν selfNHNYB0
      (8177 / 50 + 7761562113 / 131072000 * Real.pi)
      (5032 / 17325 + 6279636763 / 786432000 * Real.pi)
      (197026337979 / 599785472000 * Real.pi)
      (2955998859 / 109051904000 * Real.pi)
      (6882584258805659 / 60060000000 + 60025185476253 / 2621440000 * Real.pi) := by
  intro ν
  exact ⟨nh_nyb0_one a ha, nh_nyb0_three a ha, nh_nyb0_five a ha,
    nh_nyb0_seven a ha, nh_nyb0_square a ha⟩

end HarmonicMap
