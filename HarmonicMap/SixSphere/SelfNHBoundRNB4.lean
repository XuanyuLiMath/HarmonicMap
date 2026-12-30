module

public import HarmonicMap.SixSphere.SelfNHRawRNB4
public import HarmonicMap.SixSphere.SelfNHTransfer
public import HarmonicMap.SixSphere.SelfMYBox
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.NormNum

/-!
# The odd projections of RNB4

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

/-- Signed projections and the squared tail estimate for RNB4 in (EV13) and (7B.4). -/
theorem self_nh_rnb4 (a : 𝔼) (ha : ‖a‖ = 1) :
    let ν := (μ).map (fun ξ : 𝕊 => (⟪(ξ : 𝔼), a⟫ : ℝ))
    selfNHTable ν (selfMYRadial selfNHRNB4 (Real.sqrt (99099 / 128)))
      21.69 22.09 14.4 14.8 258.06 258.34 94 := by
  intro ν
  have hk : ((Real.sqrt (99099 / 128)) : ℝ) ^ 2 = 99099 / 128 := by
    rw [Real.sq_sqrt (by norm_num)]
  refine self_nh_transfer a ha _ _ _ _ _ _ _ _ _ _ _ _ _ (self_nh_raw_rnb4 a ha) ?_ ?_ ?_ ?_
  · refine self_my_box 224.275537777 224.275537779 0.097580076 0.097580078
      ((99099 / 128) / (32 / 2079)) (by positivity)
      ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
    · rw [div_pow, hk, Real.sq_sqrt (by norm_num)]
    · norm_num
    · norm_num
    · norm_num
    · linarith only [Real.pi_gt_d20, Real.pi_lt_d20]
    · linarith only [Real.pi_gt_d20, Real.pi_lt_d20]
    all_goals norm_num
  · refine self_my_box 1139.607643348 1139.607643350 0.012813401 0.012813403
      ((99099 / 128) / (32 / 2079 * (216 / 5577))) (by positivity)
      ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
    · rw [div_pow, hk, Real.sq_sqrt (by norm_num)]
    · norm_num
    · norm_num
    · norm_num
    · linarith only [Real.pi_gt_d20, Real.pi_lt_d20]
    · linarith only [Real.pi_gt_d20, Real.pi_lt_d20]
    all_goals norm_num
  · refine self_my_box 5197.315866132 5197.315866134 0.049679249 0.049679251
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
        (49266484383689 / 470720250000000 - 29938418031017 / 147639500800000 * Real.pi) -
        (-0.532391943)),
      sq_nonneg (
        (7700532886067227 / 48719545875000000 - 9301696551041 / 483183820800000 * Real.pi) -
        (0.097580077)),
      sq_nonneg (
        (-12774243674808299 / 120953039238281250 +
        6366902125508637 / 168899588915200000 * Real.pi) -
        (0.012813402)),
      sq_nonneg (
        (390964210951189 / 747709697109375000 +
        32674182026854639 / 2088213099315200000 * Real.pi) -
        (0.049679250))]

end HarmonicMap
