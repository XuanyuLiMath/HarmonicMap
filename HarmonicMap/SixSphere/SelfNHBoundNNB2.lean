module

public import HarmonicMap.SixSphere.SelfNHRawNNB2
public import HarmonicMap.SixSphere.SelfNHTransfer
public import HarmonicMap.SixSphere.SelfMYBox
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.NormNum

/-!
# The odd projections of NNB2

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

/-- Signed projections and the squared tail estimate for NNB2 in (EV13) and (7B.4). -/
theorem self_nh_nnb2 (a : 𝔼) (ha : ‖a‖ = 1) :
    let ν := (μ).map (fun ξ : 𝕊 => (⟪(ξ : 𝔼), a⟫ : ℝ))
    selfNHTable ν (selfMYRadial selfNHNNB2 (Real.sqrt (147 / 4)))
      16.45 16.85 115.8 116.2 18.451 18.501 12.7 := by
  intro ν
  have hk : ((Real.sqrt (147 / 4)) : ℝ) ^ 2 = 147 / 4 := by
    rw [Real.sq_sqrt (by norm_num)]
  refine self_nh_transfer a ha _ _ _ _ _ _ _ _ _ _ _ _ _ (self_nh_raw_nnb2 a ha) ?_ ?_ ?_ ?_
  · refine self_my_box 48.863089980 48.863089982 0.340659953 0.340659955
      ((147 / 4) / (32 / 2079)) (by positivity)
      ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
    · rw [div_pow, hk, Real.sq_sqrt (by norm_num)]
    · norm_num
    · norm_num
    · norm_num
    · linarith only [Real.pi_gt_d20, Real.pi_lt_d20]
    · linarith only [Real.pi_gt_d20, Real.pi_lt_d20]
    all_goals norm_num
  · refine self_my_box 248.287224597 248.287224599 0.467207894 0.467207896
      ((147 / 4) / (32 / 2079 * (216 / 5577))) (by positivity)
      ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
    · rw [div_pow, hk, Real.sq_sqrt (by norm_num)]
    · norm_num
    · norm_num
    · norm_num
    · linarith only [Real.pi_gt_d20, Real.pi_lt_d20]
    · linarith only [Real.pi_gt_d20, Real.pi_lt_d20]
    all_goals norm_num
  · refine self_my_box 1132.343345791 1132.343345793 0.016316891 0.016316893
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
        (1887 / 1540 + 7367702619 / 1835008000 * Real.pi) -
        (13.839068278)),
      sq_nonneg (
        (-393754 / 525525 + 30557883929 / 88080384000 * Real.pi) -
        (0.340659954)),
      sq_nonneg (
        (-10064 / 3578575 + 1256292064659 / 8396996608000 * Real.pi) -
        (0.467207895)),
      sq_nonneg (
        (269604902289 / 51908706304000 * Real.pi) -
        (0.016316892))]

end HarmonicMap
