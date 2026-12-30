module

public import HarmonicMap.SixSphere.SelfMYRawDV
public import HarmonicMap.SixSphere.SelfMYTransfer
public import HarmonicMap.SixSphere.SelfMYBox
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.NormNum

/-!
# The radial bounds for DV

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
symmetric lowering source. -/
theorem self_my_dv (a : 𝔼) (ha : ‖a‖ = 1) :
    let ν := (μ).map (fun ξ : 𝕊 => (⟪(ξ : 𝔼), a⟫ : ℝ))
    selfMYTable ν (selfMYRadial selfMYDV (Real.sqrt 120)⁻¹)
      (-193.82) (-193.22) 5.16 5.76 2.76 2.96 0.7 := by
  intro ν
  have hf : Continuous selfMYDV := by unfold selfMYDV; fun_prop
  have hk : ((Real.sqrt 120)⁻¹ : ℝ) ^ 2 = 1 / 120 := by
    rw [inv_pow, Real.sq_sqrt (by norm_num), one_div]
  refine self_my_transfer a ha hf _ _ _ _ _ _ _ _ _ _ _ _ (self_my_raw_dv a ha) ?_ ?_ ?_ ?_
  · refine self_my_box 0.091287092 0.091287094 (-2119.905515339) (-2119.905515337)
      (1 / 120) (by positivity) ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
    · exact hk
    · norm_num
    · norm_num
    · norm_num
    · linarith only [Real.pi_gt_d20, Real.pi_lt_d20]
    · linarith only [Real.pi_gt_d20, Real.pi_lt_d20]
    all_goals norm_num
  · refine self_my_box 0.553398590 0.553398592 9.854522127 9.854522129
      (1 / 120 * (147 / 4)) (by positivity) ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
    · rw [mul_pow, hk, Real.sq_sqrt (by norm_num)]
    · norm_num
    · norm_num
    · norm_num
    · linarith only [Real.pi_gt_d20, Real.pi_lt_d20]
    · linarith only [Real.pi_gt_d20, Real.pi_lt_d20]
    all_goals norm_num
  · refine self_my_box 2.540031064 2.540031066 1.129719306 1.129719308
      (1 / 120 * (99099 / 128)) (by positivity) ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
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
        (640634479 / 2100000 - 129501951619629789 / 167772160000000 * Real.pi) -
        (-2119.905515338)),
      sq_nonneg (
        (-31565157809 / 1051050000 + 7455289087606257 / 587202560000000 * Real.pi) -
        (9.854522128)),
      sq_nonneg (
        (2985982 / 44240625 + 4991939242330329 / 14763950080000000 * Real.pi) -
        (1.129719307))]

end HarmonicMap
