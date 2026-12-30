module

public import HarmonicMap.SixSphere.SelfNHRawRAB0
public import HarmonicMap.SixSphere.SelfNHTransfer
public import HarmonicMap.SixSphere.SelfMYBox
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.NormNum

/-!
# The odd projections of RAB0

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

/-- Signed projections and the squared tail estimate for RAB0 in (EV13) and (7B.4). -/
theorem self_nh_rab0 (a : 𝔼) (ha : ‖a‖ = 1) :
    let ν := (μ).map (fun ξ : 𝕊 => (⟪(ξ : 𝔼), a⟫ : ℝ))
    selfNHTable ν (selfMYRadial selfNHRAB0 1)
      59.56 59.96 (-0.53) (-0.13) 1.1 1.112 0.83 := by
  intro ν
  have hk : (1 : ℝ) ^ 2 = 1 := by
    norm_num
  refine self_nh_transfer a ha _ _ _ _ _ _ _ _ _ _ _ _ _ (self_nh_raw_rab0 a ha) ?_ ?_ ?_ ?_
  · refine self_my_box 8.060319472 8.060319474 7.413549979 7.413549981
      ((1) / (32 / 2079)) (by positivity)
      ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
    · rw [div_pow, hk, Real.sq_sqrt (by norm_num)]
    · norm_num
    · norm_num
    · norm_num
    · linarith only [Real.pi_gt_d20, Real.pi_lt_d20]
    · linarith only [Real.pi_gt_d20, Real.pi_lt_d20]
    all_goals norm_num
  · refine self_my_box 40.956770273 40.956770275 (-0.008156141) (-0.008156139)
      ((1) / (32 / 2079 * (216 / 5577))) (by positivity)
      ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
    · rw [div_pow, hk, Real.sq_sqrt (by norm_num)]
    · norm_num
    · norm_num
    · norm_num
    · linarith only [Real.pi_gt_d20, Real.pi_lt_d20]
    · linarith only [Real.pi_gt_d20, Real.pi_lt_d20]
    all_goals norm_num
  · refine self_my_box 186.788210144 186.788210146 0.005920638 0.005920640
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
        (283095873114823 / 60060000000000 - 18909834204327 / 524288000000 * Real.pi) -
        (-108.596302013)),
      sq_nonneg (
        (-41886015573211 / 2567565000000000 + 59517148697129 / 25165824000000 * Real.pi) -
        (7.413549980)),
      sq_nonneg (
        (-2709334225441 / 637433671875000 - 271155905577 / 218103808000000 * Real.pi) -
        (-0.008156140)),
      sq_nonneg (
        (-267764905081 / 11328934804687500 + 28062160711557 / 14831058944000000 * Real.pi) -
        (0.005920639))]

end HarmonicMap
