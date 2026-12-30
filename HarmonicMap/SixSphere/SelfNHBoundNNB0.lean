module

public import HarmonicMap.SixSphere.SelfNHRawNNB0
public import HarmonicMap.SixSphere.SelfNHTransfer
public import HarmonicMap.SixSphere.SelfMYBox
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.NormNum

/-!
# The odd projections of NNB0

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

/-- Signed projections and the squared tail estimate for NNB0 in (EV13) and (7B.4). -/
theorem self_nh_nnb0 (a : 𝔼) (ha : ‖a‖ = 1) :
    let ν := (μ).map (fun ξ : 𝕊 => (⟪(ξ : 𝔼), a⟫ : ℝ))
    selfNHTable ν (selfMYRadial selfNHNNB0 1)
      83.18 83.58 6.78 7.18 3.582 3.594 2.3 := by
  intro ν
  have hk : (1 : ℝ) ^ 2 = 1 := by
    norm_num
  refine self_nh_transfer a ha _ _ _ _ _ _ _ _ _ _ _ _ _ (self_nh_raw_nnb0 a ha) ?_ ?_ ?_ ?_
  · refine self_my_box 8.060319472 8.060319474 10.344223313 10.344223315
      ((1) / (32 / 2079)) (by positivity)
      ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
    · rw [div_pow, hk, Real.sq_sqrt (by norm_num)]
    · norm_num
    · norm_num
    · norm_num
    · linarith only [Real.pi_gt_d20, Real.pi_lt_d20]
    · linarith only [Real.pi_gt_d20, Real.pi_lt_d20]
    all_goals norm_num
  · refine self_my_box 40.956770273 40.956770275 0.170389373 0.170389375
      ((1) / (32 / 2079 * (216 / 5577))) (by positivity)
      ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
    · rw [div_pow, hk, Real.sq_sqrt (by norm_num)]
    · norm_num
    · norm_num
    · norm_num
    · linarith only [Real.pi_gt_d20, Real.pi_lt_d20]
    · linarith only [Real.pi_gt_d20, Real.pi_lt_d20]
    all_goals norm_num
  · refine self_my_box 186.788210144 186.788210146 0.019209974 0.019209976
      ((1) / (2048 / 71454383)) (by positivity)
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
        (-8177 / 200 - 2887237887 / 131072000 * Real.pi) -
        (-110.087616386)),
      sq_nonneg (
        (-1258 / 17325 + 2607636763 / 786432000 * Real.pi) -
        (10.344223314)),
      sq_nonneg (
        (32530337979 / 599785472000 * Real.pi) -
        (0.170389374)),
      sq_nonneg (
        (11335980603 / 1853882368000 * Real.pi) -
        (0.019209975))]

end HarmonicMap
