module

public import HarmonicMap.SixSphere.SelfNHRawRAB2
public import HarmonicMap.SixSphere.SelfNHTransfer
public import HarmonicMap.SixSphere.SelfMYBox
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.NormNum

/-!
# The odd projections of RAB2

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

/-- Signed projections and the squared tail estimate for RAB2 in (EV13) and (7B.4). -/
theorem self_nh_rab2 (a : 𝔼) (ha : ‖a‖ = 1) :
    let ν := (μ).map (fun ξ : 𝕊 => (⟪(ξ : 𝔼), a⟫ : ℝ))
    selfNHTable ν (selfMYRadial selfNHRAB2 (Real.sqrt (147 / 4)))
      15.67 16.07 67.59 67.99 1.102 1.152 4.15 := by
  intro ν
  have hk : ((Real.sqrt (147 / 4)) : ℝ) ^ 2 = 147 / 4 := by
    rw [Real.sq_sqrt (by norm_num)]
  refine self_nh_transfer a ha _ _ _ _ _ _ _ _ _ _ _ _ _ (self_nh_raw_rab2 a ha) ?_ ?_ ?_ ?_
  · refine self_my_box 48.863089980 48.863089982 0.324870359 0.324870361
      ((147 / 4) / (32 / 2079)) (by positivity)
      ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
    · rw [div_pow, hk, Real.sq_sqrt (by norm_num)]
    · norm_num
    · norm_num
    · norm_num
    · linarith only [Real.pi_gt_d20, Real.pi_lt_d20]
    · linarith only [Real.pi_gt_d20, Real.pi_lt_d20]
    all_goals norm_num
  · refine self_my_box 248.287224597 248.287224599 0.273046582 0.273046584
      ((147 / 4) / (32 / 2079 * (216 / 5577))) (by positivity)
      ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
    · rw [div_pow, hk, Real.sq_sqrt (by norm_num)]
    · norm_num
    · norm_num
    · norm_num
    · linarith only [Real.pi_gt_d20, Real.pi_lt_d20]
    · linarith only [Real.pi_gt_d20, Real.pi_lt_d20]
    all_goals norm_num
  · refine self_my_box 1132.343345791 1132.343345793 0.000994866 0.000994868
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
        (655648965972601 / 3993990000000000 + 293414553019797 / 58720256000000 * Real.pi) -
        (15.862132077)),
      sq_nonneg (
        (217085897023867 / 1797295500000000 + 22887675687827 / 352321536000000 * Real.pi) -
        (0.324870360)),
      sq_nonneg (
        (-3384450438057863 / 821014569375000000 +
        538785432501339 / 6106906624000000 * Real.pi) -
        (0.273046583)),
      sq_nonneg (
        (-56461847127443 / 198256359082031250 +
        12082214840079 / 29662117888000000 * Real.pi) -
        (0.000994867))]

end HarmonicMap
