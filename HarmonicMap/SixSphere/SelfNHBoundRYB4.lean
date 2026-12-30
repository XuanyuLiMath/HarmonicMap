module

public import HarmonicMap.SixSphere.SelfNHRawRYB4
public import HarmonicMap.SixSphere.SelfNHTransfer
public import HarmonicMap.SixSphere.SelfMYBox
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.NormNum

/-!
# The odd projections of RYB4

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

/-- Signed projections and the squared tail estimate for RYB4 in (EV13) and (7B.4). -/
theorem self_nh_ryb4 (a : 𝔼) (ha : ‖a‖ = 1) :
    let ν := (μ).map (fun ξ : 𝕊 => (⟪(ξ : 𝔼), a⟫ : ℝ))
    selfNHTable ν (selfMYRadial selfNHRYB4 (Real.sqrt (99099 / 128)))
      (-394.92) (-394.52) 752.71 753.11 594.9 595.18 233 := by
  intro ν
  have hk : ((Real.sqrt (99099 / 128)) : ℝ) ^ 2 = 99099 / 128 := by
    rw [Real.sq_sqrt (by norm_num)]
  refine self_nh_transfer a ha _ _ _ _ _ _ _ _ _ _ _ _ _ (self_nh_raw_ryb4 a ha) ?_ ?_ ?_ ?_
  · refine self_my_box 224.275537777 224.275537779 (-1.759968826) (-1.759968824)
      ((99099 / 128) / (32 / 2079)) (by positivity)
      ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
    · rw [div_pow, hk, Real.sq_sqrt (by norm_num)]
    · norm_num
    · norm_num
    · norm_num
    · linarith only [Real.pi_gt_d20, Real.pi_lt_d20]
    · linarith only [Real.pi_gt_d20, Real.pi_lt_d20]
    all_goals norm_num
  · refine self_my_box 1139.607643348 1139.607643350 0.660668508 0.660668510
      ((99099 / 128) / (32 / 2079 * (216 / 5577))) (by positivity)
      ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
    · rw [div_pow, hk, Real.sq_sqrt (by norm_num)]
    · norm_num
    · norm_num
    · norm_num
    · linarith only [Real.pi_gt_d20, Real.pi_lt_d20]
    · linarith only [Real.pi_gt_d20, Real.pi_lt_d20]
    all_goals norm_num
  · refine self_my_box 5197.315866132 5197.315866134 0.114489454 0.114489456
      ((99099 / 128) / (2048 / 71454383)) (by positivity)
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
        (-25853386483689 / 52302250000000 - 6746782681 / 46137344000 * Real.pi) -
        (-0.953710536)),
      sq_nonneg (
        (-1092351663072409 / 1804427625000000 - 305214545059 / 830472192000 * Real.pi) -
        (-1.759968825)),
      sq_nonneg (
        (2579827004818212 / 6719613291015625 + 929900118811 / 10556224307200 * Real.pi) -
        (0.660668509)),
      sq_nonneg (
        (437313424348811 / 83078855234375000 + 5672042695169 / 163141648384000 * Real.pi) -
        (0.114489455))]

end HarmonicMap
