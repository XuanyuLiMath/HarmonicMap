module

public import HarmonicMap.SixSphere.SelfNHRawNBV
public import HarmonicMap.SixSphere.SelfNHTransfer
public import HarmonicMap.SixSphere.SelfMYBox
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.NormNum

/-!
# The odd projections of NBV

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

/-- Signed projections and the squared tail estimate for NBV in (7B.5). -/
theorem self_nh_nbv (a : 𝔼) (ha : ‖a‖ = 1) :
    let ν := (μ).map (fun ξ : 𝕊 => (⟪(ξ : 𝔼), a⟫ : ℝ))
    selfNHTable ν (selfMYRadial selfNHNBV (Real.sqrt 6)⁻¹)
      51.16 52.16 2.3 3.3 (-0.92) (-0.86) 0.44 := by
  intro ν
  have hk : ((Real.sqrt 6)⁻¹ : ℝ) ^ 2 = 1 / 6 := by
    rw [inv_pow, Real.sq_sqrt (by norm_num), one_div]
  refine self_nh_transfer a ha _ _ _ _ _ _ _ _ _ _ _ _ _ (self_nh_raw_nbv a ha) ?_ ?_ ?_ ?_
  · refine self_my_box 3.290611644 3.290611646 15.697263319 15.697263321
      ((1 / 6) / (32 / 2079)) (by positivity)
      ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
    · rw [div_pow, hk, Real.sq_sqrt (by norm_num)]
    · norm_num
    · norm_num
    · norm_num
    · linarith only [Real.pi_gt_d20, Real.pi_lt_d20]
    · linarith only [Real.pi_gt_d20, Real.pi_lt_d20]
    all_goals norm_num
  · refine self_my_box 16.720531446 16.720531448 0.166248980 0.166248982
      ((1 / 6) / (32 / 2079 * (216 / 5577))) (by positivity)
      ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
    · rw [div_pow, hk, Real.sq_sqrt (by norm_num)]
    · norm_num
    · norm_num
    · norm_num
    · linarith only [Real.pi_gt_d20, Real.pi_lt_d20]
    · linarith only [Real.pi_gt_d20, Real.pi_lt_d20]
    all_goals norm_num
  · refine self_my_box 76.255967470 76.255967472 (-0.011657979) (-0.011657977)
      ((1 / 6) / (2048 / 71454383)) (by positivity)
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
        (-432089 / 8800 + 862105257 / 52428800 * Real.pi) -
        (2.557293733)),
      sq_nonneg (
        (20333377 / 900900 - 18351612121 / 8388608000 * Real.pi) -
        (15.697263320)),
      sq_nonneg (
        (1734 / 20449 + 15550749837 / 599785472000 * Real.pi) -
        (0.166248981)),
      sq_nonneg (
        (-4233525489 / 1140850688000 * Real.pi) -
        (-0.011657978))]

end HarmonicMap
