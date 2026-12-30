module

public import HarmonicMap.SixSphere.SelfMYIntegral
public import HarmonicMap.Defs.SelfNHProfiles
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Raw radial moments of RNV0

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

private theorem nh_rnv0_one (a : 𝔼) (ha : ‖a‖ = 1) :
    let ν := (μ).map (fun ξ : 𝕊 => (⟪(ξ : 𝔼), a⟫ : ℝ))
    let r := fun t : ℝ => Real.sqrt (1 - t ^ 2)
    (∫ t, (r t) * selfNHRNV0 (r t) ∂ν) =
      59117903503211 / 85800000000 + 1084011930453 / 33554432000 * Real.pi := by
  intro ν r
  let c : ℕ → ℝ
    | 1 => 2032 / 5
    | 2 => 89618441 / 100000
    | 3 => -255822423 / 1024000
    | 4 => -2821538943 / 25600000
    | 5 => -504688741 / 5120000
    | 6 => 4660013429 / 640000000
    | 7 => 524127 / 5120000
    | 8 => -973594539 / 3200000000
    | 9 => 162129 / 5120000
    | 10 => -67467917 / 3200000000
    | 12 => -104907 / 1600000000
    | _ => 0
  refine self_my_integral a ha (fun r =>
    r * selfNHRNV0 r) 13 c _ ?_ ?_
  · intro x
    norm_num [sum_range_succ, c, selfNHRNV0]
    ring
  · norm_num [sum_range_succ, c, selfWRMoment]
    ring

private theorem nh_rnv0_three (a : 𝔼) (ha : ‖a‖ = 1) :
    let ν := (μ).map (fun ξ : 𝕊 => (⟪(ξ : 𝔼), a⟫ : ℝ))
    let r := fun t : ℝ => Real.sqrt (1 - t ^ 2)
    (∫ t, (r t) * ((1 - (r t) ^ 2) - 1 / 9) * selfNHRNV0 (r t) ∂ν) =
      11248405803863 / 7335900000000 + 4825049428229 / 1610612736000 * Real.pi := by
  intro ν r
  let c : ℕ → ℝ
    | 1 => 16256 / 45
    | 2 => 89618441 / 112500
    | 3 => -241331741 / 384000
    | 4 => -3181294439 / 3200000
    | 5 => 7474499107 / 46080000
    | 6 => 672126369607 / 5760000000
    | 7 => 303092779 / 3072000
    | 8 => -24165484513 / 3200000000
    | 9 => -1140037 / 15360000
    | 10 => 1644521503 / 5760000000
    | 11 => -162129 / 5120000
    | 12 => 201844247 / 9600000000
    | 14 => 104907 / 1600000000
    | _ => 0
  refine self_my_integral a ha (fun r =>
    r * ((1 - r ^ 2) - 1 / 9) * selfNHRNV0 r) 15 c _ ?_ ?_
  · intro x
    norm_num [sum_range_succ, c, selfNHRNV0]
    ring
  · norm_num [sum_range_succ, c, selfWRMoment]
    ring

private theorem nh_rnv0_five (a : 𝔼) (ha : ‖a‖ = 1) :
    let ν := (μ).map (fun ξ : 𝕊 => (⟪(ξ : 𝔼), a⟫ : ℝ))
    let r := fun t : ℝ => Real.sqrt (1 - t ^ 2)
    (∫ t, (r t) * ((1 - (r t) ^ 2) ^ 2 - 6 / 13 * (1 - (r t) ^ 2) + 3 / 143) *
      selfNHRNV0 (r t) ∂ν) =
      399512164759 / 101989387500000 + 14800346220393 / 153545080832000 * Real.pi := by
  intro ν r
  let c : ℕ → ℝ
    | 1 => 32512 / 143
    | 2 => 8147131 / 16250
    | 3 => -1400244823 / 1830400
    | 4 => -65912921407 / 45760000
    | 5 => 26928969501 / 36608000
    | 6 => 4895503123201 / 4576000000
    | 7 => -14367915853 / 146432000
    | 8 => -11127782188229 / 91520000000
    | 9 => -6570257053 / 66560000
    | 10 => 64376417581 / 8320000000
    | 11 => 3571071 / 66560000
    | 12 => -11308896587 / 41600000000
    | 13 => 162129 / 5120000
    | 14 => -872886641 / 41600000000
    | 16 => -104907 / 1600000000
    | _ => 0
  refine self_my_integral a ha (fun r =>
    r * ((1 - r ^ 2) ^ 2 - 6 / 13 * (1 - r ^ 2) + 3 / 143) *
      selfNHRNV0 r) 17 c _ ?_ ?_
  · intro x
    norm_num [sum_range_succ, c, selfNHRNV0]
    ring
  · norm_num [sum_range_succ, c, selfWRMoment]
    ring

private theorem nh_rnv0_seven (a : 𝔼) (ha : ‖a‖ = 1) :
    let ν := (μ).map (fun ξ : 𝕊 => (⟪(ξ : 𝔼), a⟫ : ℝ))
    let r := fun t : ℝ => Real.sqrt (1 - t ^ 2)
    (∫ t, (r t) * ((1 - (r t) ^ 2) ^ 3 - 15 / 17 * (1 - (r t) ^ 2) ^ 2 +
        3 / 17 * (1 - (r t) ^ 2) - 1 / 221) * selfNHRNV0 (r t) ∂ν) =
      4685838847 / 453157392187500 + 8371482606897 / 949187772416000 * Real.pi := by
  intro ν r
  let c : ℕ → ℝ
    | 1 => 130048 / 1105
    | 2 => 10543346 / 40625
    | 3 => -2284571223 / 3536000
    | 4 => -6745020783 / 5200000
    | 5 => 167572790557 / 141440000
    | 6 => 2137730875721 / 1040000000
    | 7 => -1801955533 / 2263040
    | 8 => -11855493734077 / 10400000000
    | 9 => 2725664427 / 66560000
    | 10 => 1048810450279 / 8320000000
    | 11 => 505569769 / 5120000
    | 12 => -328465913017 / 41600000000
    | 13 => -36159 / 1024000
    | 14 => 831017511 / 3200000000
    | 15 => -162129 / 5120000
    | 16 => 13404721 / 640000000
    | 18 => 104907 / 1600000000
    | _ => 0
  refine self_my_integral a ha (fun r =>
    r * ((1 - r ^ 2) ^ 3 - 15 / 17 * (1 - r ^ 2) ^ 2 +
        3 / 17 * (1 - r ^ 2) - 1 / 221) * selfNHRNV0 r) 19 c _ ?_ ?_
  · intro x
    norm_num [sum_range_succ, c, selfNHRNV0]
    ring
  · norm_num [sum_range_succ, c, selfWRMoment]
    ring

private theorem nh_rnv0_square (a : 𝔼) (ha : ‖a‖ = 1) :
    let ν := (μ).map (fun ξ : 𝕊 => (⟪(ξ : 𝔼), a⟫ : ℝ))
    let r := fun t : ℝ => Real.sqrt (1 - t ^ 2)
    (∫ t, selfNHRNV0 (r t) ^ 2 ∂ν) =
      2402005521163655176553035367749 / 4199395200000000000000000 +
        577650869422786259971283817 / 10995116277760000000000 * Real.pi := by
  intro ν r
  let c : ℕ → ℝ
    | 0 => 4129024 / 25
    | 1 => 11381542007 / 15625
    | 2 => 6000874484707981 / 10000000000
    | 3 => -27513100427843343 / 51200000000
    | 4 => -141069117744893375231 / 655360000000000
    | 5 => -7581810130779298611 / 65536000000000
    | 6 => 1221155184115630074743 / 16384000000000000
    | 7 => 1476737308039659057 / 81920000000000
    | 8 => 617732233964422567517 / 81920000000000000
    | 9 => -2074846743008360517 / 1638400000000000
    | 10 => 18960425583062786991 / 409600000000000000
    | 11 => 266127595632524697 / 4096000000000000
    | 12 => -12560085236789412237 / 2048000000000000000
    | 13 => 37586003119128359 / 8192000000000000
    | 14 => -1981740427537582159 / 10240000000000000000
    | 15 => -1364357850669 / 128000000000000
    | 16 => 131863326084779091 / 10240000000000000000
    | 17 => -11048475097671 / 8192000000000000
    | 18 => 4960467353530381 / 10240000000000000000
    | 19 => -17008467003 / 4096000000000000
    | 20 => 7077856768719 / 2560000000000000000
    | 22 => 11005478649 / 2560000000000000000
    | _ => 0
  refine self_my_integral a ha (fun r =>
    selfNHRNV0 r ^ 2) 23 c _ ?_ ?_
  · intro x
    norm_num [sum_range_succ, c, selfNHRNV0]
    ring
  · norm_num [sum_range_succ, c, selfWRMoment]
    ring

/-- The monic projections and squared mass of RNV0. -/
theorem self_nh_raw_rnv0 (a : 𝔼) (ha : ‖a‖ = 1) :
    let ν := (μ).map (fun ξ : 𝕊 => (⟪(ξ : 𝔼), a⟫ : ℝ))
    selfNHRaw ν selfNHRNV0
      (59117903503211 / 85800000000 + 1084011930453 / 33554432000 * Real.pi)
      (11248405803863 / 7335900000000 + 4825049428229 / 1610612736000 * Real.pi)
      (399512164759 / 101989387500000 + 14800346220393 / 153545080832000 * Real.pi)
      (4685838847 / 453157392187500 + 8371482606897 / 949187772416000 * Real.pi)
      (2402005521163655176553035367749 / 4199395200000000000000000 +
        577650869422786259971283817 / 10995116277760000000000 * Real.pi) := by
  intro ν
  exact ⟨nh_rnv0_one a ha, nh_rnv0_three a ha, nh_rnv0_five a ha,
    nh_rnv0_seven a ha, nh_rnv0_square a ha⟩

end HarmonicMap
