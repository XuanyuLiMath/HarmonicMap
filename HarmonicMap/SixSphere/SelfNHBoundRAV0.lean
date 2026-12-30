module

public import HarmonicMap.SixSphere.SelfNHRawRAV0
public import HarmonicMap.SixSphere.SelfNHTransfer
public import HarmonicMap.SixSphere.SelfMYBox
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.NormNum

/-!
# The odd projections of RAV0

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

/-- Signed projections and the squared tail estimate for RAV0 in (EV13) and (7B.4). -/
theorem self_nh_rav0 (a : 𝔼) (ha : ‖a‖ = 1) :
    let ν := (μ).map (fun ξ : 𝕊 => (⟪(ξ : 𝔼), a⟫ : ℝ))
    selfNHTable ν (selfMYRadial selfNHRAV0 1)
      9.17 9.57 (-2.26) (-1.86) (-0.598) (-0.586) 0.39 := by
  intro ν
  have hk : (1 : ℝ) ^ 2 = 1 := by
    norm_num
  refine self_nh_transfer a ha _ _ _ _ _ _ _ _ _ _ _ _ _ (self_nh_raw_rav0 a ha) ?_ ?_ ?_ ?_
  · refine self_my_box 8.060319472 8.060319474 1.163030651 1.163030653
      ((1) / (32 / 2079)) (by positivity)
      ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
    · rw [div_pow, hk, Real.sq_sqrt (by norm_num)]
    · norm_num
    · norm_num
    · norm_num
    · linarith only [Real.pi_gt_d20, Real.pi_lt_d20]
    · linarith only [Real.pi_gt_d20, Real.pi_lt_d20]
    all_goals norm_num
  · refine self_my_box 40.956770273 40.956770275 (-0.050179682) (-0.050179680)
      ((1) / (32 / 2079 * (216 / 5577))) (by positivity)
      ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
    · rw [div_pow, hk, Real.sq_sqrt (by norm_num)]
    · norm_num
    · norm_num
    · norm_num
    · linarith only [Real.pi_gt_d20, Real.pi_lt_d20]
    · linarith only [Real.pi_gt_d20, Real.pi_lt_d20]
    all_goals norm_num
  · refine self_my_box 186.788210144 186.788210146 (-0.003167896) (-0.003167894)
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
        (159608491753 / 33000000000 - 1832925367893 / 41943040000 * Real.pi) -
        (-132.452065560)),
      sq_nonneg (
        (-25848650067041 / 256756500000000 + 809835446011 / 2013265920000 * Real.pi) -
        (1.163030652)),
      sq_nonneg (
        (-518865604759 / 509946937500000 - 3003497568873 / 191931351040000 * Real.pi) -
        (-0.050179681)),
      sq_nonneg (
        (-281980219 / 174291304687500 - 1195807225137 / 1186484715520000 * Real.pi) -
        (-0.003167895))]

end HarmonicMap
