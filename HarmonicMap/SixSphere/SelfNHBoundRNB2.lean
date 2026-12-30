module

public import HarmonicMap.SixSphere.SelfNHRawRNB2
public import HarmonicMap.SixSphere.SelfNHTransfer
public import HarmonicMap.SixSphere.SelfMYBox
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.NormNum

/-!
# The odd projections of RNB2

III.7B.5 of `main.tex`. Restore the multiplier of each retained
coordinate and subtract four squared projections from the full mass.
-/

open MeasureTheory Metric Set Matrix
open scoped ContDiff RealInnerProductSpace Matrix.Norms.Frobenius

public section

namespace HarmonicMap

local notation "𝔼" => EuclideanSpace ℝ (Fin 7)
local notation "𝔽" => EuclideanSpace ℝ (Fin 6)
local notation "𝕊" => sphere (0 : 𝔼) 1
local notation "μ" => sphereMeasure 𝔼

/-- Signed projections and the squared tail estimate for RNB2 in (EV13) and (7B.4). -/
theorem self_nh_rnb2 (a : 𝔼) (ha : ‖a‖ = 1) :
    let ν := (μ).map (fun ξ : 𝕊 => (⟪(ξ : 𝔼), a⟫ : ℝ))
    selfNHTable ν (selfMYRadial selfNHRNB2 (Real.sqrt (147 / 4)))
      13.85 14.25 211.9 212.3 53.571 53.621 30 := by
  intro ν
  have hk : ((Real.sqrt (147 / 4)) : ℝ) ^ 2 = 147 / 4 := by
    rw [Real.sq_sqrt (by norm_num)]
  refine self_nh_transfer a ha _ _ _ _ _ _ _ _ _ _ _ _ _ (self_nh_raw_rnb2 a ha) ?_ ?_ ?_ ?_
  · refine self_my_box 48.863089980 48.863089982 0.287535717 0.287535719
      ((147 / 4) / (32 / 2079)) (by positivity)
      ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
    · rw [div_pow, hk, Real.sq_sqrt (by norm_num)]
    · norm_num
    · norm_num
    · norm_num
    · linarith only [Real.pi_gt_d20, Real.pi_lt_d20]
    · linarith only [Real.pi_gt_d20, Real.pi_lt_d20]
    all_goals norm_num
  · refine self_my_box 248.287224597 248.287224599 0.854266172 0.854266174
      ((147 / 4) / (32 / 2079 * (216 / 5577))) (by positivity)
      ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
    · rw [div_pow, hk, Real.sq_sqrt (by norm_num)]
    · norm_num
    · norm_num
    · norm_num
    · linarith only [Real.pi_gt_d20, Real.pi_lt_d20]
    · linarith only [Real.pi_gt_d20, Real.pi_lt_d20]
    all_goals norm_num
  · refine self_my_box 1132.343345791 1132.343345793 0.047331958 0.047331960
      ((147 / 4) / (2048 / 71454383)) (by positivity)
      ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
    · rw [div_pow, hk, Real.sq_sqrt (by norm_num)]
    · norm_num
    · norm_num
    · norm_num
    · linarith only [Real.pi_gt_d20, Real.pi_lt_d20]
    · linarith only [Real.pi_gt_d20, Real.pi_lt_d20]
    all_goals norm_num
  · rw [hk]
    linarith only [Real.pi_gt_d20, Real.pi_lt_d20,
      sq_nonneg (
        (48261737395151 / 16302000000000 + 93308541834603 / 46976204800000 * Real.pi) -
        (9.200605378)),
      sq_nonneg (
        (-955350957073867 / 359459100000000 + 37749229800139 / 40265318400000 * Real.pi) -
        (0.287535718)),
      sq_nonneg (
        (91676489037863 / 164202913875000000 +
        1123362719198067 / 4133906022400000 * Real.pi) -
        (0.854266173)),
      sq_nonneg (
        (40969426302443 / 39651271816406250 +
        2447987792600247 / 166107860172800000 * Real.pi) -
        (0.047331959))]

end HarmonicMap
