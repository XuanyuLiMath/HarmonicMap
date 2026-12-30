module

public import HarmonicMap.SixSphere.SelfNHRawRBB
public import HarmonicMap.SixSphere.SelfNHTransfer
public import HarmonicMap.SixSphere.SelfMYBox
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.NormNum

/-!
# The odd projections of RBB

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

/-- Signed projections and the squared tail estimate for RBB in (7B.5). -/
theorem self_nh_rbb (a : 𝔼) (ha : ‖a‖ = 1) :
    let ν := (μ).map (fun ξ : 𝕊 => (⟪(ξ : 𝔼), a⟫ : ℝ))
    selfNHTable ν (selfMYRadial selfNHRBB (Real.sqrt 6)⁻¹)
      (-7.9) (-6.9) 23.5 24.5 4.392 4.452 2.64 := by
  intro ν
  have hk : ((Real.sqrt 6)⁻¹ : ℝ) ^ 2 = 1 / 6 := by
    rw [inv_pow, Real.sq_sqrt (by norm_num), one_div]
  refine self_nh_transfer a ha _ _ _ _ _ _ _ _ _ _ _ _ _ (self_nh_raw_rbb a ha) ?_ ?_ ?_ ?_
  · refine self_my_box 3.290611644 3.290611646 (-2.234889959) (-2.234889957)
      ((1 / 6) / (32 / 2079)) (by positivity)
      ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
    · rw [div_pow, hk, Real.sq_sqrt (by norm_num)]
    · norm_num
    · norm_num
    · norm_num
    · linarith only [Real.pi_gt_d20, Real.pi_lt_d20]
    · linarith only [Real.pi_gt_d20, Real.pi_lt_d20]
    all_goals norm_num
  · refine self_my_box 16.720531446 16.720531448 1.435067586 1.435067588
      ((1 / 6) / (32 / 2079 * (216 / 5577))) (by positivity)
      ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
    · rw [div_pow, hk, Real.sq_sqrt (by norm_num)]
    · norm_num
    · norm_num
    · norm_num
    · linarith only [Real.pi_gt_d20, Real.pi_lt_d20]
    · linarith only [Real.pi_gt_d20, Real.pi_lt_d20]
    all_goals norm_num
  · refine self_my_box 76.255967470 76.255967472 0.057932580 0.057932582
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
        (164553585477 / 10485760000 * Real.pi) -
        (49.301179433)),
      sq_nonneg (
        (-358053086729 / 503316480000 * Real.pi) -
        (-2.234889958)),
      sq_nonneg (
        (1686029074017 / 3690987520000 * Real.pi) -
        (1.435067587)),
      sq_nonneg (
        (5469846795039 / 296621178880000 * Real.pi) -
        (0.057932581))]

end HarmonicMap
