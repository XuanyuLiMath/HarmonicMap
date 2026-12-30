module

public import HarmonicMap.SixSphere.SelfMYIntegral
public import HarmonicMap.Defs.SelfNHProfiles
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Raw radial moments of RAV0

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

private theorem nh_rav0_one (a : 𝔼) (ha : ‖a‖ = 1) :
    let ν := (μ).map (fun ξ : 𝕊 => (⟪(ξ : 𝔼), a⟫ : ℝ))
    let r := fun t : ℝ => Real.sqrt (1 - t ^ 2)
    (∫ t, (r t) * selfNHRAV0 (r t) ∂ν) =
      159608491753 / 33000000000 - 1832925367893 / 41943040000 * Real.pi := by
  intro ν r
  let c : ℕ → ℝ
    | 1 => -248 / 5
    | 2 => -570911 / 500000
    | 3 => -62243817 / 1280000
    | 4 => 47318871 / 5120000
    | 5 => -459774299 / 6400000
    | 6 => -5809920629 / 3200000000
    | 7 => -3755487 / 6400000
    | 8 => 722266539 / 16000000000
    | 9 => -162129 / 6400000
    | 10 => 67467917 / 16000000000
    | 12 => 104907 / 8000000000
    | _ => 0
  refine self_my_integral a ha (fun r =>
    r * selfNHRAV0 r) 13 c _ ?_ ?_
  · intro x
    norm_num [sum_range_succ, c, selfNHRAV0]
    ring
  · norm_num [sum_range_succ, c, selfWRMoment]
    ring

private theorem nh_rav0_three (a : 𝔼) (ha : ‖a‖ = 1) :
    let ν := (μ).map (fun ξ : 𝕊 => (⟪(ξ : 𝔼), a⟫ : ℝ))
    let r := fun t : ℝ => Real.sqrt (1 - t ^ 2)
    (∫ t, (r t) * ((1 - (r t) ^ 2) - 1 / 9) * selfNHRAV0 (r t) ∂ν) =
      -25848650067041 / 256756500000000 + 809835446011 / 2013265920000 * Real.pi := by
  intro ν r
  let c : ℕ → ℝ
    | 1 => -1984 / 45
    | 2 => -570911 / 562500
    | 3 => 3060061 / 480000
    | 4 => 449131381 / 48000000
    | 5 => -877222627 / 57600000
    | 6 => -312648014407 / 28800000000
    | 7 => 273861653 / 3840000
    | 8 => 89074853539 / 48000000000
    | 9 => 10834117 / 19200000
    | 10 => -1192131103 / 28800000000
    | 11 => 162129 / 6400000
    | 12 => -201844247 / 48000000000
    | 14 => -104907 / 8000000000
    | _ => 0
  refine self_my_integral a ha (fun r =>
    r * ((1 - r ^ 2) - 1 / 9) * selfNHRAV0 r) 15 c _ ?_ ?_
  · intro x
    norm_num [sum_range_succ, c, selfNHRAV0]
    ring
  · norm_num [sum_range_succ, c, selfWRMoment]
    ring

private theorem nh_rav0_five (a : 𝔼) (ha : ‖a‖ = 1) :
    let ν := (μ).map (fun ξ : 𝕊 => (⟪(ξ : 𝔼), a⟫ : ℝ))
    let r := fun t : ℝ => Real.sqrt (1 - t ^ 2)
    (∫ t, (r t) * ((1 - (r t) ^ 2) ^ 2 - 6 / 13 * (1 - (r t) ^ 2) + 3 / 143) *
      selfNHRAV0 (r t) ∂ν) =
      -518865604759 / 509946937500000 - 3003497568873 / 191931351040000 * Real.pi := by
  intro ν r
  let c : ℕ → ℝ
    | 1 => -3968 / 143
    | 2 => -51901 / 81250
    | 3 => 112348183 / 2288000
    | 4 => 1584893119 / 228800000
    | 5 => -685383261 / 45760000
    | 6 => -374681808001 / 22880000000
    | 7 => 866855041 / 14080000
    | 8 => 5518862898629 / 457600000000
    | 9 => -5903135267 / 83200000
    | 10 => -78319899181 / 41600000000
    | 11 => -45578751 / 83200000
    | 12 => 8041632587 / 208000000000
    | 13 => -162129 / 6400000
    | 14 => 872886641 / 208000000000
    | 16 => 104907 / 8000000000
    | _ => 0
  refine self_my_integral a ha (fun r =>
    r * ((1 - r ^ 2) ^ 2 - 6 / 13 * (1 - r ^ 2) + 3 / 143) *
      selfNHRAV0 r) 17 c _ ?_ ?_
  · intro x
    norm_num [sum_range_succ, c, selfNHRAV0]
    ring
  · norm_num [sum_range_succ, c, selfWRMoment]
    ring

private theorem nh_rav0_seven (a : 𝔼) (ha : ‖a‖ = 1) :
    let ν := (μ).map (fun ξ : 𝕊 => (⟪(ξ : 𝔼), a⟫ : ℝ))
    let r := fun t : ℝ => Real.sqrt (1 - t ^ 2)
    (∫ t, (r t) * ((1 - (r t) ^ 2) ^ 3 - 15 / 17 * (1 - (r t) ^ 2) ^ 2 +
        3 / 17 * (1 - (r t) ^ 2) - 1 / 221) * selfNHRAV0 (r t) ∂ν) =
      -281980219 / 174291304687500 - 1195807225137 / 1186484715520000 * Real.pi := by
  intro ν r
  let c : ℕ → ℝ
    | 1 => -15872 / 1105
    | 2 => -67166 / 203125
    | 3 => 247260183 / 4420000
    | 4 => 111498159 / 26000000
    | 5 => -10110890077 / 176800000
    | 6 => -83154466121 / 5200000000
    | 7 => 199155701 / 4160000
    | 8 => 1211044598077 / 52000000000
    | 9 => -8543154027 / 83200000
    | 10 => -547009867879 / 41600000000
    | 11 => 452050391 / 6400000
    | 12 => 396290969017 / 208000000000
    | 13 => 682431 / 1280000
    | 14 => -579689511 / 16000000000
    | 15 => 162129 / 6400000
    | 16 => -13404721 / 3200000000
    | 18 => -104907 / 8000000000
    | _ => 0
  refine self_my_integral a ha (fun r =>
    r * ((1 - r ^ 2) ^ 3 - 15 / 17 * (1 - r ^ 2) ^ 2 +
        3 / 17 * (1 - r ^ 2) - 1 / 221) * selfNHRAV0 r) 19 c _ ?_ ?_
  · intro x
    norm_num [sum_range_succ, c, selfNHRAV0]
    ring
  · norm_num [sum_range_succ, c, selfWRMoment]
    ring

private theorem nh_rav0_square (a : 𝔼) (ha : ‖a‖ = 1) :
    let ν := (μ).map (fun ξ : 𝕊 => (⟪(ξ : 𝔼), a⟫ : ℝ))
    let r := fun t : ℝ => Real.sqrt (1 - t ^ 2)
    (∫ t, selfNHRAV0 (r t) ^ 2 ∂ν) =
      1161436344916443007753223872937 / 52492440000000000000000000 -
        34248855437691943944323223 / 68719476736000000000000 * Real.pi := by
  intro ν r
  let c : ℕ → ℝ
    | 0 => 61504 / 25
    | 1 => 17698241 / 156250
    | 2 => 1206299893744921 / 250000000000
    | 3 => -257841320392713 / 320000000000
    | 4 => 387894350170589833 / 40960000000000
    | 5 => -227193852784539891 / 409600000000000
    | 6 => 2922337401371960751353 / 409600000000000000
    | 7 => -591073781403294543 / 512000000000000
    | 8 => 5311352001232034503201 / 1024000000000000000
    | 9 => 2511538668860314683 / 10240000000000000
    | 10 => 930767801411744412171 / 10240000000000000000
    | 11 => -134011172654526183 / 25600000000000000
    | 12 => 24947868482894090811 / 6400000000000000000
    | 13 => -29087991854219161 / 51200000000000000
    | 14 => 4274804433406903091 / 256000000000000000000
    | 15 => -7295973776289 / 800000000000000
    | 16 => 124777969973989233 / 128000000000000000000
    | 17 => -11726459664711 / 51200000000000000
    | 18 => 4855003087546381 / 256000000000000000000
    | 19 => -17008467003 / 25600000000000000
    | 20 => 7077856768719 / 64000000000000000000
    | 22 => 11005478649 / 64000000000000000000
    | _ => 0
  refine self_my_integral a ha (fun r =>
    selfNHRAV0 r ^ 2) 23 c _ ?_ ?_
  · intro x
    norm_num [sum_range_succ, c, selfNHRAV0]
    ring
  · norm_num [sum_range_succ, c, selfWRMoment]
    ring

/-- The monic projections and squared mass of RAV0. -/
theorem self_nh_raw_rav0 (a : 𝔼) (ha : ‖a‖ = 1) :
    let ν := (μ).map (fun ξ : 𝕊 => (⟪(ξ : 𝔼), a⟫ : ℝ))
    selfNHRaw ν selfNHRAV0
      (159608491753 / 33000000000 - 1832925367893 / 41943040000 * Real.pi)
      (-25848650067041 / 256756500000000 + 809835446011 / 2013265920000 * Real.pi)
      (-518865604759 / 509946937500000 - 3003497568873 / 191931351040000 * Real.pi)
      (-281980219 / 174291304687500 - 1195807225137 / 1186484715520000 * Real.pi)
      (1161436344916443007753223872937 / 52492440000000000000000000 -
        34248855437691943944323223 / 68719476736000000000000 * Real.pi) := by
  intro ν
  exact ⟨nh_rav0_one a ha, nh_rav0_three a ha, nh_rav0_five a ha,
    nh_rav0_seven a ha, nh_rav0_square a ha⟩

end HarmonicMap
