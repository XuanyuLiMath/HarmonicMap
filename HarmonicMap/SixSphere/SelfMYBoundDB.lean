module

public import HarmonicMap.SixSphere.SelfMYRawDB
public import HarmonicMap.SixSphere.SelfMYTransfer
public import HarmonicMap.SixSphere.SelfMYBox
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.NormNum

/-!
# The radial bounds for DB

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

/-- Signed projections and the tail estimate for the b coefficient of the
symmetric lowering source. -/
theorem self_my_db (a : 𝔼) (ha : ‖a‖ = 1) :
    let ν := (μ).map (fun ξ : 𝕊 => (⟪(ξ : 𝔼), a⟫ : ℝ))
    selfMYTable ν (selfMYRadial selfMYDB (Real.sqrt 120)⁻¹)
      63.99 64.59 1.13 1.73 (-6.35) (-6.15) 0.75 := by
  intro ν
  have hf : Continuous selfMYDB := by unfold selfMYDB; fun_prop
  have hk : ((Real.sqrt 120)⁻¹ : ℝ) ^ 2 = 1 / 120 := by
    rw [inv_pow, Real.sq_sqrt (by norm_num), one_div]
  refine self_my_transfer a ha hf _ _ _ _ _ _ _ _ _ _ _ _ (self_my_raw_db a ha) ?_ ?_ ?_ ?_
  · refine self_my_box 0.091287092 0.091287094 704.213701523 704.213701525
      (1 / 120) (by positivity) ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
    · exact hk
    · norm_num
    · norm_num
    · norm_num
    · linarith only [Real.pi_gt_d20, Real.pi_lt_d20]
    · linarith only [Real.pi_gt_d20, Real.pi_lt_d20]
    all_goals norm_num
  · refine self_my_box 0.553398590 0.553398592 2.596152915 2.596152917
      (1 / 120 * (147 / 4)) (by positivity) ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
    · rw [mul_pow, hk, Real.sq_sqrt (by norm_num)]
    · norm_num
    · norm_num
    · norm_num
    · linarith only [Real.pi_gt_d20, Real.pi_lt_d20]
    · linarith only [Real.pi_gt_d20, Real.pi_lt_d20]
    all_goals norm_num
  · refine self_my_box 2.540031064 2.540031066 (-2.460931159) (-2.460931157)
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
        (6788835023 / 21000000 + 406866429207081009 / 3355443200000000 * Real.pi) -
        (704.213701524)),
      sq_nonneg (
        (-336037470199 / 10510500000 + 516891232657027701 / 46976204800000000 * Real.pi) -
        (2.596152916)),
      sq_nonneg (
        (-625143884 / 1548421875 - 17577893601117441 / 26843545600000000 * Real.pi) -
        (-2.460931158))]

end HarmonicMap
