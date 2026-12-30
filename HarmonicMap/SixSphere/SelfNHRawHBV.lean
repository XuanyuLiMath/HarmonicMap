module

public import HarmonicMap.SixSphere.SelfMYIntegral
public import HarmonicMap.Defs.SelfNHProfiles
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Raw radial moments of HBV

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

private theorem nh_hbv_one (a : 𝔼) (ha : ‖a‖ = 1) :
    let ν := (μ).map (fun ξ : 𝕊 => (⟪(ξ : 𝔼), a⟫ : ℝ))
    let r := fun t : ℝ => Real.sqrt (1 - t ^ 2)
    (∫ t, (r t) * selfNHHBV (r t) ∂ν) =
      1871241 / 17600 + 3944311579 / 524288000 * Real.pi := by
  intro ν r
  let c : ℕ → ℝ
    | 1 => -54247 / 800
    | 2 => -1789029 / 3200
    | 3 => 233643577 / 480000
    | 4 => 5332203 / 6400
    | 5 => -145849959 / 320000
    | 6 => -18207 / 256
    | 7 => 11711929 / 320000
    | 9 => 3927 / 32000
    | _ => 0
  refine self_my_integral a ha (fun r =>
    r * selfNHHBV r) 10 c _ ?_ ?_
  · intro x
    norm_num [sum_range_succ, c, selfNHHBV]
    ring
  · norm_num [sum_range_succ, c, selfWRMoment]
    ring

private theorem nh_hbv_three (a : 𝔼) (ha : ‖a‖ = 1) :
    let ν := (μ).map (fun ξ : 𝕊 => (⟪(ξ : 𝔼), a⟫ : ℝ))
    let r := fun t : ℝ => Real.sqrt (1 - t ^ 2)
    (∫ t, (r t) * ((1 - (r t) ^ 2) - 1 / 9) * selfNHHBV (r t) ∂ν) =
      -6690571 / 600600 + 143487804469 / 150994944000 * Real.pi := by
  intro ν r
  let c : ℕ → ℝ
    | 1 => -54247 / 900
    | 2 => -198781 / 400
    | 3 => 135130151 / 270000
    | 4 => 4158897 / 3200
    | 5 => -428110189 / 480000
    | 6 => -5736803 / 6400
    | 7 => 1406345063 / 2880000
    | 8 => 18207 / 256
    | 9 => -35031067 / 960000
    | 11 => -3927 / 32000
    | _ => 0
  refine self_my_integral a ha (fun r =>
    r * ((1 - r ^ 2) - 1 / 9) * selfNHHBV r) 12 c _ ?_ ?_
  · intro x
    norm_num [sum_range_succ, c, selfNHHBV]
    ring
  · norm_num [sum_range_succ, c, selfWRMoment]
    ring

private theorem nh_hbv_five (a : 𝔼) (ha : ‖a‖ = 1) :
    let ν := (μ).map (fun ξ : 𝕊 => (⟪(ξ : 𝔼), a⟫ : ℝ))
    let r := fun t : ℝ => Real.sqrt (1 - t ^ 2)
    (∫ t, (r t) * ((1 - (r t) ^ 2) ^ 2 - 6 / 13 * (1 - (r t) ^ 2) + 3 / 143) *
      selfNHHBV (r t) ∂ν) =
      -867 / 20449 - 15810672947 / 239914188800 * Real.pi := by
  intro ν r
  let c : ℕ → ℝ
    | 1 => -54247 / 1430
    | 2 => -162639 / 520
    | 3 => 24857779 / 66000
    | 4 => 6068745 / 4576
    | 5 => -282915287 / 264000
    | 6 => -860580477 / 457600
    | 7 => 82946949461 / 68640000
    | 8 => 78422139 / 83200
    | 9 => -2130002447 / 4160000
    | 10 => -18207 / 256
    | 11 => 151469677 / 4160000
    | 13 => 3927 / 32000
    | _ => 0
  refine self_my_integral a ha (fun r =>
    r * ((1 - r ^ 2) ^ 2 - 6 / 13 * (1 - r ^ 2) + 3 / 143) *
      selfNHHBV r) 14 c _ ?_ ?_
  · intro x
    norm_num [sum_range_succ, c, selfNHHBV]
    ring
  · norm_num [sum_range_succ, c, selfWRMoment]
    ring

private theorem nh_hbv_seven (a : 𝔼) (ha : ‖a‖ = 1) :
    let ν := (μ).map (fun ξ : 𝕊 => (⟪(ξ : 𝔼), a⟫ : ℝ))
    let r := fun t : ℝ => Real.sqrt (1 - t ^ 2)
    (∫ t, (r t) * ((1 - (r t) ^ 2) ^ 3 - 15 / 17 * (1 - (r t) ^ 2) ^ 2 +
        3 / 17 * (1 - (r t) ^ 2) - 1 / 221) * selfNHHBV (r t) ∂ν) =
      -7018751531 / 2281701376000 * Real.pi := by
  intro ν r
  let c : ℕ → ℝ
    | 1 => -6382 / 325
    | 2 => -105237 / 650
    | 3 => 98079013 / 414375
    | 4 => 5358879 / 5200
    | 5 => -4255456237 / 4420000
    | 6 => -2475963 / 1040
    | 7 => 7746686343 / 4420000
    | 8 => 7756191 / 3200
    | 9 => -159499314587 / 106080000
    | 10 => -6296103 / 6400
    | 11 => 170596251 / 320000
    | 12 => 18207 / 256
    | 13 => -11628769 / 320000
    | 15 => -3927 / 32000
    | _ => 0
  refine self_my_integral a ha (fun r =>
    r * ((1 - r ^ 2) ^ 3 - 15 / 17 * (1 - r ^ 2) ^ 2 +
        3 / 17 * (1 - r ^ 2) - 1 / 221) * selfNHHBV r) 16 c _ ?_ ?_
  · intro x
    norm_num [sum_range_succ, c, selfNHHBV]
    ring
  · norm_num [sum_range_succ, c, selfWRMoment]
    ring

private theorem nh_hbv_square (a : 𝔼) (ha : ‖a‖ = 1) :
    let ν := (μ).map (fun ξ : 𝕊 => (⟪(ξ : 𝔼), a⟫ : ℝ))
    let r := fun t : ℝ => Real.sqrt (1 - t ^ 2)
    (∫ t, selfNHHBV (r t) ^ 2 ∂ν) =
      37071319930241531647 / 1643241600000000 +
        26855301378083211 / 53687091200000 * Real.pi := by
  intro ν r
  let c : ℕ → ℝ
    | 0 => 2942737009 / 640000
    | 1 => 97049456163 / 1280000
    | 2 => 189349004726999 / 768000000
    | 3 => -168257313253011 / 256000000
    | 4 => -145807198540031171 / 230400000000
    | 5 => 170286627337047 / 128000000
    | 6 => 1040001262157843 / 3200000000
    | 7 => -890506693624209 / 1024000000
    | 8 => 1534036175291767 / 12288000000
    | 9 => 16087140962469 / 128000000
    | 10 => -1443087224833801 / 51200000000
    | 11 => -1024316334153 / 204800000
    | 12 => 125714225121181 / 102400000000
    | 13 => -71498889 / 4096000
    | 14 => 45992745183 / 5120000000
    | 16 => 15421329 / 1024000000
    | _ => 0
  refine self_my_integral a ha (fun r =>
    selfNHHBV r ^ 2) 17 c _ ?_ ?_
  · intro x
    norm_num [sum_range_succ, c, selfNHHBV]
    ring
  · norm_num [sum_range_succ, c, selfWRMoment]
    ring

/-- The monic projections and squared mass of HBV. -/
theorem self_nh_raw_hbv (a : 𝔼) (ha : ‖a‖ = 1) :
    let ν := (μ).map (fun ξ : 𝕊 => (⟪(ξ : 𝔼), a⟫ : ℝ))
    selfNHRaw ν selfNHHBV
      (1871241 / 17600 + 3944311579 / 524288000 * Real.pi)
      (-6690571 / 600600 + 143487804469 / 150994944000 * Real.pi)
      (-867 / 20449 - 15810672947 / 239914188800 * Real.pi)
      (-7018751531 / 2281701376000 * Real.pi)
      (37071319930241531647 / 1643241600000000 +
        26855301378083211 / 53687091200000 * Real.pi) := by
  intro ν
  exact ⟨nh_hbv_one a ha, nh_hbv_three a ha, nh_hbv_five a ha,
    nh_hbv_seven a ha, nh_hbv_square a ha⟩

end HarmonicMap
