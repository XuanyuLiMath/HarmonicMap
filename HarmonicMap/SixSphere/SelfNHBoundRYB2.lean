module

public import HarmonicMap.SixSphere.SelfNHRawRYB2
public import HarmonicMap.SixSphere.SelfNHTransfer
public import HarmonicMap.SixSphere.SelfMYBox
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.NormNum

/-!
# The odd projections of RYB2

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

/-- Signed projections and the squared tail estimate for RYB2 in (EV13) and (7B.4). -/
theorem self_nh_ryb2 (a : 𝔼) (ha : ‖a‖ = 1) :
    let ν := (μ).map (fun ξ : 𝕊 => (⟪(ξ : 𝔼), a⟫ : ℝ))
    selfNHTable ν (selfMYRadial selfNHRYB2 (Real.sqrt (147 / 4)))
      871.69 872.09 478.55 478.95 132.77 132.82 72.5 := by
  intro ν
  have hk : ((Real.sqrt (147 / 4)) : ℝ) ^ 2 = 147 / 4 := by
    rw [Real.sq_sqrt (by norm_num)]
  refine self_nh_transfer a ha _ _ _ _ _ _ _ _ _ _ _ _ _ (self_nh_raw_ryb2 a ha) ?_ ?_ ?_ ?_
  · refine self_my_box 48.863089980 48.863089982 17.843471583 17.843471585
      ((147 / 4) / (32 / 2079)) (by positivity)
      ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
    · rw [div_pow, hk, Real.sq_sqrt (by norm_num)]
    · norm_num
    · norm_num
    · norm_num
    · linarith only [Real.pi_gt_d20, Real.pi_lt_d20]
    · linarith only [Real.pi_gt_d20, Real.pi_lt_d20]
    all_goals norm_num
  · refine self_my_box 248.287224597 248.287224599 1.928206810 1.928206812
      ((147 / 4) / (32 / 2079 * (216 / 5577))) (by positivity)
      ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
    · rw [div_pow, hk, Real.sq_sqrt (by norm_num)]
    · norm_num
    · norm_num
    · norm_num
    · linarith only [Real.pi_gt_d20, Real.pi_lt_d20]
    · linarith only [Real.pi_gt_d20, Real.pi_lt_d20]
    all_goals norm_num
  · refine self_my_box 1132.343345791 1132.343345793 0.117274404 0.117274406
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
        (-2621107888762197 / 266266000000000 - 6361257381 / 1835008000 * Real.pi) -
        (-20.734622130)),
      sq_nonneg (
        (390274483823867 / 39939900000000 + 226311483929 / 88080384000 * Real.pi) -
        (17.843471584)),
      sq_nonneg (
        (993301068283773 / 7819186375000000 + 4814259904659 / 8396996608000 * Real.pi) -
        (1.928206811)),
      sq_nonneg (
        (-45446174782329 / 13217090605468750 + 1994544902289 / 51908706304000 * Real.pi) -
        (0.117274405))]

end HarmonicMap
