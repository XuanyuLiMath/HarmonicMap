module

public import HarmonicMap.SixSphere.SelfNHRawNYB4
public import HarmonicMap.SixSphere.SelfNHTransfer
public import HarmonicMap.SixSphere.SelfMYBox
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.NormNum

/-!
# The odd projections of NYB4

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

/-- Signed projections and the squared tail estimate for NYB4 in (EV13) and (7B.4). -/
theorem self_nh_nyb4 (a : 𝔼) (ha : ‖a‖ = 1) :
    let ν := (μ).map (fun ξ : 𝕊 => (⟪(ξ : 𝔼), a⟫ : ℝ))
    selfNHTable ν (selfMYRadial selfNHNYB4 (Real.sqrt (99099 / 128)))
      (-216.39) (-215.99) 377.93 378.33 445.11 445.39 179 := by
  intro ν
  have hk : ((Real.sqrt (99099 / 128)) : ℝ) ^ 2 = 99099 / 128 := by
    rw [Real.sq_sqrt (by norm_num)]
  refine self_nh_transfer a ha _ _ _ _ _ _ _ _ _ _ _ _ _ (self_nh_raw_nyb4 a ha) ?_ ?_ ?_ ?_
  · refine self_my_box 224.275537777 224.275537779 (-0.963958888) (-0.963958886)
      ((99099 / 128) / (32 / 2079)) (by positivity)
      ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
    · rw [div_pow, hk, Real.sq_sqrt (by norm_num)]
    · norm_num
    · norm_num
    · norm_num
    · linarith only [Real.pi_gt_d20, Real.pi_lt_d20]
    · linarith only [Real.pi_gt_d20, Real.pi_lt_d20]
    all_goals norm_num
  · refine self_my_box 1139.607643348 1139.607643350 0.331800071 0.331800073
      ((99099 / 128) / (32 / 2079 * (216 / 5577))) (by positivity)
      ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
    · rw [div_pow, hk, Real.sq_sqrt (by norm_num)]
    · norm_num
    · norm_num
    · norm_num
    · linarith only [Real.pi_gt_d20, Real.pi_lt_d20]
    · linarith only [Real.pi_gt_d20, Real.pi_lt_d20]
    all_goals norm_num
  · refine self_my_box 5197.315866132 5197.315866134 0.085669151 0.085669153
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
        (-20128 / 825825 - 7772062681 / 46137344000 * Real.pi) -
        (-0.553589948)),
      sq_nonneg (
        (-1791392 / 7432425 - 191106065059 / 830472192000 * Real.pi) -
        (-0.963958887)),
      sq_nonneg (
        (4577344 / 39364325 + 55705749447 / 812017254400 * Real.pi) -
        (0.331800072)),
      sq_nonneg (
        (56832 / 105079975 + 260039932657 / 9596567552000 * Real.pi) -
        (0.085669152))]

end HarmonicMap
