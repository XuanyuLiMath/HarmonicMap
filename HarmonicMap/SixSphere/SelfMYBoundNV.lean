module

public import HarmonicMap.SixSphere.SelfMYRawNV
public import HarmonicMap.SixSphere.SelfMYTransfer
public import HarmonicMap.SixSphere.SelfMYBox
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.NormNum

/-!
# The radial bounds for NV

III.7B.2 of `main.tex`. Normalize each of the three low moments
and subtract their exact squared norms from the total.
-/

open MeasureTheory Metric Set Matrix
open scoped ContDiff RealInnerProductSpace Matrix.Norms.Frobenius

public section

namespace HarmonicMap

local notation "𝔼" => EuclideanSpace ℝ (Fin 7)
local notation "𝔽" => EuclideanSpace ℝ (Fin 6)
local notation "𝕊" => sphere (0 : 𝔼) 1
local notation "μ" => sphereMeasure 𝔼

/-- Signed projections and the tail estimate for the v coefficient of the
tangential source. -/
theorem self_my_nv (a : 𝔼) (ha : ‖a‖ = 1) :
    let ν := (μ).map (fun ξ : 𝕊 => (⟪(ξ : 𝔼), a⟫ : ℝ))
    selfMYTable ν (selfMYRadial selfMYNV 1)
      301.7 303.7 4.5 6.5 (-5.95) (-5.05) 0.33 := by
  intro ν
  have hf : Continuous selfMYNV := by unfold selfMYNV; fun_prop
  have hk : (1 : ℝ) ^ 2 = 1 := by
    norm_num
  refine self_my_transfer a ha hf _ _ _ _ _ _ _ _ _ _ _ _ (self_my_raw_nv a ha) ?_ ?_ ?_ ?_
  · refine self_my_box 0.999999999 1.000000001 302.682130724 302.682130726
      1 (by positivity) ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
    · exact hk
    · norm_num
    · norm_num
    · norm_num
    · linarith only [Real.pi_gt_d20, Real.pi_lt_d20]
    · linarith only [Real.pi_gt_d20, Real.pi_lt_d20]
    all_goals norm_num
  · refine self_my_box 6.062177825 6.062177827 0.904661196 0.904661198
      (1 * (147 / 4)) (by positivity) ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
    · rw [mul_pow, hk, Real.sq_sqrt (by norm_num)]
    · norm_num
    · norm_num
    · norm_num
    · linarith only [Real.pi_gt_d20, Real.pi_lt_d20]
    · linarith only [Real.pi_gt_d20, Real.pi_lt_d20]
    all_goals norm_num
  · refine self_my_box 27.824646223 27.824646225 (-0.198696505) (-0.198696503)
      (1 * (99099 / 128)) (by positivity) ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
    · rw [mul_pow, hk, Real.sq_sqrt (by norm_num)]
    · norm_num
    · norm_num
    · norm_num
    · linarith only [Real.pi_gt_d20, Real.pi_lt_d20]
    · linarith only [Real.pi_gt_d20, Real.pi_lt_d20]
    all_goals norm_num
  · rw [hk]
    linarith only [Real.pi_gt_d20, Real.pi_lt_d20,
      sq_nonneg (
        (7164450103231 / 38438400000 + 6210526817114421 / 167772160000000 * Real.pi) -
        (302.682130725)),
      sq_nonneg (
        (129432282491 / 44844800000 - 370379221858473 / 587202560000000 * Real.pi) -
        (0.904661197)),
      sq_nonneg (
        (-2904283859 / 19819800000 - 245136071974481 / 14763950080000000 * Real.pi) -
        (-0.198696504))]

end HarmonicMap
