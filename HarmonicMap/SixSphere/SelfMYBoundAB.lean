module

public import HarmonicMap.SixSphere.SelfMYRawAB
public import HarmonicMap.SixSphere.SelfMYTransfer
public import HarmonicMap.SixSphere.SelfMYBox
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.NormNum

/-!
# The radial bounds for AB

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
raising source. -/
theorem self_my_ab (a : 𝔼) (ha : ‖a‖ = 1) :
    let ν := (μ).map (fun ξ : 𝕊 => (⟪(ξ : 𝔼), a⟫ : ℝ))
    selfMYTable ν (selfMYRadial selfMYAB 1)
      (-213.8) (-211.8) 174 176 (-21.62) (-20.72) 1.88 := by
  intro ν
  have hf : Continuous selfMYAB := by unfold selfMYAB; fun_prop
  have hk : (1 : ℝ) ^ 2 = 1 := by
    norm_num
  refine self_my_transfer a ha hf _ _ _ _ _ _ _ _ _ _ _ _ (self_my_raw_ab a ha) ?_ ?_ ?_ ?_
  · refine self_my_box 0.999999999 1.000000001 (-212.774113047) (-212.774113045)
      1 (by positivity) ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
    · exact hk
    · norm_num
    · norm_num
    · norm_num
    · linarith only [Real.pi_gt_d20, Real.pi_lt_d20]
    · linarith only [Real.pi_gt_d20, Real.pi_lt_d20]
    all_goals norm_num
  · refine self_my_box 6.062177825 6.062177827 28.865060443 28.865060445
      (1 * (147 / 4)) (by positivity) ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
    · rw [mul_pow, hk, Real.sq_sqrt (by norm_num)]
    · norm_num
    · norm_num
    · norm_num
    · linarith only [Real.pi_gt_d20, Real.pi_lt_d20]
    · linarith only [Real.pi_gt_d20, Real.pi_lt_d20]
    all_goals norm_num
  · refine self_my_box 27.824646223 27.824646225 (-0.760872961) (-0.760872959)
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
        (-16466565171401 / 120120000000 - 404210416317150999 / 16777216000000000 * Real.pi) -
        (-212.774113046)),
      sq_nonneg (
        (6644813603401 / 420420000000 + 976421365388274189 / 234881024000000000 * Real.pi) -
        (28.865060444)),
      sq_nonneg (
        (-16255435619 / 61936875000 - 234233651926983539 / 1476395008000000000 * Real.pi) -
        (-0.760872960))]

end HarmonicMap
