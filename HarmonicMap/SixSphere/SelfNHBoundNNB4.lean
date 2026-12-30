module

public import HarmonicMap.SixSphere.SelfNHRawNNB4
public import HarmonicMap.SixSphere.SelfNHTransfer
public import HarmonicMap.SixSphere.SelfMYBox
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.NormNum

/-!
# The odd projections of NNB4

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

/-- Signed projections and the squared tail estimate for NNB4 in (EV13) and (7B.4). -/
theorem self_nh_nnb4 (a : 𝔼) (ha : ‖a‖ = 1) :
    let ν := (μ).map (fun ξ : 𝕊 => (⟪(ξ : 𝔼), a⟫ : ℝ))
    selfNHTable ν (selfMYRadial selfNHNNB4 (Real.sqrt (99099 / 128)))
      93.21 93.61 37.85 38.25 128.49 128.77 34.8 := by
  intro ν
  have hk : ((Real.sqrt (99099 / 128)) : ℝ) ^ 2 = 99099 / 128 := by
    rw [Real.sq_sqrt (by norm_num)]
  refine self_nh_transfer a ha _ _ _ _ _ _ _ _ _ _ _ _ _ (self_nh_raw_nnb4 a ha) ?_ ?_ ?_ ?_
  · refine self_my_box 224.275537777 224.275537779 0.416473193 0.416473195
      ((99099 / 128) / (32 / 2079)) (by positivity)
      ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
    · rw [div_pow, hk, Real.sq_sqrt (by norm_num)]
    · norm_num
    · norm_num
    · norm_num
    · linarith only [Real.pi_gt_d20, Real.pi_lt_d20]
    · linarith only [Real.pi_gt_d20, Real.pi_lt_d20]
    all_goals norm_num
  · refine self_my_box 1139.607643348 1139.607643350 0.033385539 0.033385541
      ((99099 / 128) / (32 / 2079 * (216 / 5577))) (by positivity)
      ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
    · rw [div_pow, hk, Real.sq_sqrt (by norm_num)]
    · norm_num
    · norm_num
    · norm_num
    · linarith only [Real.pi_gt_d20, Real.pi_lt_d20]
    · linarith only [Real.pi_gt_d20, Real.pi_lt_d20]
    all_goals norm_num
  · refine self_my_box 5197.315866132 5197.315866134 0.024749810 0.024749812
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
        (5032 / 825825 - 10335262681 / 46137344000 * Real.pi) -
        (-0.697657338)),
      sq_nonneg (
        (447848 / 7432425 + 94165134941 / 830472192000 * Real.pi) -
        (0.416473194)),
      sq_nonneg (
        (-1144336 / 39364325 + 209861302811 / 10556224307200 * Real.pi) -
        (0.033385540)),
      sq_nonneg (
        (-14208 / 105079975 + 1292269255169 / 163141648384000 * Real.pi) -
        (0.024749811))]

end HarmonicMap
