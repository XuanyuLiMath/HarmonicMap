module

public import HarmonicMap.SixSphere.SelfNHRawHYB4
public import HarmonicMap.SixSphere.SelfNHTransfer
public import HarmonicMap.SixSphere.SelfMYBox
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.NormNum

/-!
# The odd projections of HYB4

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

/-- Signed projections and the squared tail estimate for HYB4 in (EV13) and (7B.4). -/
theorem self_nh_hyb4 (a : 𝔼) (ha : ‖a‖ = 1) :
    let ν := (μ).map (fun ξ : 𝕊 => (⟪(ξ : 𝔼), a⟫ : ℝ))
    selfNHTable ν (selfMYRadial selfNHHYB4 (Real.sqrt (99099 / 128)))
      31.29 31.69 105.86 106.26 191.82 192.1 63.5 := by
  intro ν
  have hk : ((Real.sqrt (99099 / 128)) : ℝ) ^ 2 = 99099 / 128 := by
    rw [Real.sq_sqrt (by norm_num)]
  refine self_nh_transfer a ha _ _ _ _ _ _ _ _ _ _ _ _ _ (self_nh_raw_hyb4 a ha) ?_ ?_ ?_ ?_
  · refine self_my_box 224.275537777 224.275537779 0.140386777 0.140386779
      ((99099 / 128) / (32 / 2079)) (by positivity)
      ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
    · rw [div_pow, hk, Real.sq_sqrt (by norm_num)]
    · norm_num
    · norm_num
    · norm_num
    · linarith only [Real.pi_gt_d20, Real.pi_lt_d20]
    · linarith only [Real.pi_gt_d20, Real.pi_lt_d20]
    all_goals norm_num
  · refine self_my_box 1139.607643348 1139.607643350 0.093068445 0.093068447
      ((99099 / 128) / (32 / 2079 * (216 / 5577))) (by positivity)
      ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
    · rw [div_pow, hk, Real.sq_sqrt (by norm_num)]
    · norm_num
    · norm_num
    · norm_num
    · linarith only [Real.pi_gt_d20, Real.pi_lt_d20]
    · linarith only [Real.pi_gt_d20, Real.pi_lt_d20]
    all_goals norm_num
  · refine self_my_box 5197.315866132 5197.315866134 0.036933678 0.036933680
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
        (-9822622681 / 46137344000 * Real.pi) -
        (-0.668843860)),
      sq_nonneg (
        (37110894941 / 830472192000 * Real.pi) -
        (0.140386778)),
      sq_nonneg (
        (312723990811 / 10556224307200 * Real.pi) -
        (0.093068446)),
      sq_nonneg (
        (1917951175169 / 163141648384000 * Real.pi) -
        (0.036933679))]

end HarmonicMap
