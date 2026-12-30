module

public import HarmonicMap.SixSphere.SelfMYIntegral
public import HarmonicMap.Defs.SelfNHProfiles
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Raw radial moments of NYB4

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

private theorem nh_nyb4_one (a : 𝔼) (ha : ‖a‖ = 1) :
    let ν := (μ).map (fun ξ : 𝕊 => (⟪(ξ : 𝔼), a⟫ : ℝ))
    let r := fun t : ℝ => Real.sqrt (1 - t ^ 2)
    (∫ t, (r t) * selfNHNYB4 (r t) ∂ν) =
      -20128 / 825825 - 7772062681 / 46137344000 * Real.pi := by
  intro ν r
  let c : ℕ → ℝ
    | 1 => 476891 / 825
    | 2 => 2516 / 25
    | 3 => -78251593 / 27500
    | 4 => -85544 / 275
    | 5 => 1440894527 / 330000
    | 6 => 258519 / 1100
    | 7 => -1038114317 / 440000
    | 8 => -1887 / 100
    | 9 => 5239381 / 20000
    | 11 => 16269 / 40000
    | _ => 0
  refine self_my_integral a ha (fun r =>
    r * selfNHNYB4 r) 12 c _ ?_ ?_
  · intro x
    norm_num [sum_range_succ, c, selfNHNYB4]
    ring
  · norm_num [sum_range_succ, c, selfWRMoment]
    ring

private theorem nh_nyb4_three (a : 𝔼) (ha : ‖a‖ = 1) :
    let ν := (μ).map (fun ξ : 𝕊 => (⟪(ξ : 𝔼), a⟫ : ℝ))
    let r := fun t : ℝ => Real.sqrt (1 - t ^ 2)
    (∫ t, (r t) * ((1 - (r t) ^ 2) - 1 / 9) * selfNHNYB4 (r t) ∂ν) =
      -1791392 / 7432425 - 191106065059 / 830472192000 * Real.pi := by
  intro ν r
  let c : ℕ → ℝ
    | 1 => 3815128 / 7425
    | 2 => 20128 / 225
    | 3 => -192270011 / 61875
    | 4 => -933436 / 2475
    | 5 => 90810583 / 13500
    | 6 => 38998 / 75
    | 7 => -1279782443 / 198000
    | 8 => -830909 / 3300
    | 9 => 10265159909 / 3960000
    | 10 => 1887 / 100
    | 11 => -15696451 / 60000
    | 13 => -16269 / 40000
    | _ => 0
  refine self_my_integral a ha (fun r =>
    r * ((1 - r ^ 2) - 1 / 9) * selfNHNYB4 r) 14 c _ ?_ ?_
  · intro x
    norm_num [sum_range_succ, c, selfNHNYB4]
    ring
  · norm_num [sum_range_succ, c, selfWRMoment]
    ring

private theorem nh_nyb4_five (a : 𝔼) (ha : ‖a‖ = 1) :
    let ν := (μ).map (fun ξ : 𝕊 => (⟪(ξ : 𝔼), a⟫ : ℝ))
    let r := fun t : ℝ => Real.sqrt (1 - t ^ 2)
    (∫ t, (r t) * ((1 - (r t) ^ 2) ^ 2 - 6 / 13 * (1 - (r t) ^ 2) + 3 / 143) *
      selfNHNYB4 (r t) ∂ν) =
      4577344 / 39364325 + 55705749447 / 812017254400 * Real.pi := by
  intro ν r
  let c : ℕ → ℝ
    | 1 => 7630256 / 23595
    | 2 => 40256 / 715
    | 3 => -1463599216 / 589875
    | 4 => -2586448 / 7865
    | 5 => 4364174161 / 589875
    | 6 => 27947728 / 39325
    | 7 => -128390847137 / 11797500
    | 8 => -222037 / 325
    | 9 => 1587821333 / 195000
    | 10 => 3775887 / 14300
    | 11 => -15799512241 / 5720000
    | 12 => -1887 / 100
    | 13 => 67949263 / 260000
    | 15 => 16269 / 40000
    | _ => 0
  refine self_my_integral a ha (fun r =>
    r * ((1 - r ^ 2) ^ 2 - 6 / 13 * (1 - r ^ 2) + 3 / 143) *
      selfNHNYB4 r) 16 c _ ?_ ?_
  · intro x
    norm_num [sum_range_succ, c, selfNHNYB4]
    ring
  · norm_num [sum_range_succ, c, selfWRMoment]
    ring

private theorem nh_nyb4_seven (a : 𝔼) (ha : ‖a‖ = 1) :
    let ν := (μ).map (fun ξ : 𝕊 => (⟪(ξ : 𝔼), a⟫ : ℝ))
    let r := fun t : ℝ => Real.sqrt (1 - t ^ 2)
    (∫ t, (r t) * ((1 - (r t) ^ 2) ^ 3 - 15 / 17 * (1 - (r t) ^ 2) ^ 2 +
        3 / 17 * (1 - (r t) ^ 2) - 1 / 221) * selfNHNYB4 (r t) ∂ν) =
      56832 / 105079975 + 260039932657 / 9596567552000 * Real.pi := by
  intro ν r
  let c : ℕ → ℝ
    | 1 => 30521024 / 182325
    | 2 => 9472 / 325
    | 3 => -2491942088 / 1519375
    | 4 => -829984 / 3575
    | 5 => 5930815114 / 911625
    | 6 => 103008 / 143
    | 7 => -122625836291 / 9116250
    | 8 => -3920446 / 3575
    | 9 => 188385566631 / 12155000
    | 10 => 229733 / 275
    | 11 => -4175173877 / 429000
    | 12 => -12099 / 44
    | 13 => 34869181 / 11968
    | 14 => 1887 / 100
    | 15 => -1044431 / 4000
    | 17 => -16269 / 40000
    | _ => 0
  refine self_my_integral a ha (fun r =>
    r * ((1 - r ^ 2) ^ 3 - 15 / 17 * (1 - r ^ 2) ^ 2 +
        3 / 17 * (1 - r ^ 2) - 1 / 221) * selfNHNYB4 r) 18 c _ ?_ ?_
  · intro x
    norm_num [sum_range_succ, c, selfNHNYB4]
    ring
  · norm_num [sum_range_succ, c, selfWRMoment]
    ring

private theorem nh_nyb4_square (a : 𝔼) (ha : ‖a‖ = 1) :
    let ν := (μ).map (fun ξ : 𝕊 => (⟪(ξ : 𝔼), a⟫ : ℝ))
    let r := fun t : ℝ => Real.sqrt (1 - t ^ 2)
    (∫ t, selfNHNYB4 (r t) ^ 2 ∂ν) =
      1201954900752172549 / 2791223982421875 +
        2842187616419043 / 81201725440000 * Real.pi := by
  intro ν r
  let c : ℕ → ℝ
    | 0 => 227425025881 / 680625
    | 1 => 2399715512 / 20625
    | 2 => -37202586290963 / 11343750
    | 3 => -5288294817002 / 5671875
    | 4 => 89041135023196691 / 6806250000
    | 5 => 16566773328907 / 5671875
    | 6 => -20745877789993781 / 756250000
    | 7 => -103243236828329 / 22687500
    | 8 => 3555036281981036587 / 108900000000
    | 9 => 4048324379281 / 1100000
    | 10 => -145377655113792161 / 6600000000
    | 11 => -347672050095871 / 242000000
    | 12 => 4555241794144738027 / 580800000000
    | 13 => 4662313928313 / 22000000
    | 14 => -1084376349583587 / 880000000
    | 15 => -19391074293 / 2000000
    | 16 => 53366855451479 / 800000000
    | 17 => -30699603 / 2000000
    | 18 => 85239489489 / 400000000
    | 20 => 264680361 / 1600000000
    | _ => 0
  refine self_my_integral a ha (fun r =>
    selfNHNYB4 r ^ 2) 21 c _ ?_ ?_
  · intro x
    norm_num [sum_range_succ, c, selfNHNYB4]
    ring
  · norm_num [sum_range_succ, c, selfWRMoment]
    ring

/-- The monic projections and squared mass of NYB4. -/
theorem self_nh_raw_nyb4 (a : 𝔼) (ha : ‖a‖ = 1) :
    let ν := (μ).map (fun ξ : 𝕊 => (⟪(ξ : 𝔼), a⟫ : ℝ))
    selfNHRaw ν selfNHNYB4
      (-20128 / 825825 - 7772062681 / 46137344000 * Real.pi)
      (-1791392 / 7432425 - 191106065059 / 830472192000 * Real.pi)
      (4577344 / 39364325 + 55705749447 / 812017254400 * Real.pi)
      (56832 / 105079975 + 260039932657 / 9596567552000 * Real.pi)
      (1201954900752172549 / 2791223982421875 +
        2842187616419043 / 81201725440000 * Real.pi) := by
  intro ν
  exact ⟨nh_nyb4_one a ha, nh_nyb4_three a ha, nh_nyb4_five a ha,
    nh_nyb4_seven a ha, nh_nyb4_square a ha⟩

end HarmonicMap
