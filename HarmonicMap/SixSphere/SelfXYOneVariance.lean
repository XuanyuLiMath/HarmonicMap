module

public import HarmonicMap.Sphere.Measure
import HarmonicMap.Sphere.ParityParts
import Mathlib.Probability.Moments.Variance
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-!
# Angular variance of the squared profile

III.4C.1, `main.tex` lines 14676–14685. Replacing the optimal
constant for the squared profile by the square of the angular mean
gives an upper bound. Factoring the difference of squares then
costs at most four times the variance of the original profile.
-/

open MeasureTheory Metric ProbabilityTheory

public section

namespace HarmonicMap

local notation "𝔽" => EuclideanSpace ℝ (Fin (5 + 1))
local notation "𝕋" => sphere (0 : 𝔽) 1
local notation "σ" => sphereMeasure 𝔽

/-- The angular mass splits into the squared mean and the centered mass. -/
theorem self_xy_one_variance {f : 𝕋 → ℝ} (hf : Continuous f) :
    let m := ∫ η, f η ∂σ
    (∫ η, f η ^ 2 ∂σ) = m ^ 2 + ∫ η, (f η - m) ^ 2 ∂σ := by
  intro m
  have hi := memLp_of_continuous_sphere hf
  have hv : (∫ η, (f η - m) ^ 2 ∂σ) = (∫ η, f η ^ 2 ∂σ) - m ^ 2 :=
    (variance_eq_integral hi.aemeasurable).symm.trans (variance_eq_sub hi)
  linarith only [hv]

private theorem xy_one_center {g : 𝕋 → ℝ} (hg : Continuous g) (c : ℝ) :
    (∫ η, (g η - ∫ ξ, g ξ ∂σ) ^ 2 ∂σ) ≤ ∫ η, (g η - c) ^ 2 ∂σ := by
  have hi := memLp_of_continuous_sphere hg
  have hj := memLp_of_continuous_sphere (hg.sub (continuous_const (y := c)))
  calc
    _ = variance g σ := (variance_eq_integral hi.aemeasurable).symm
    _ = variance (fun η => g η - c) σ := (variance_sub_const hi.aestronglyMeasurable c).symm
    _ ≤ _ := (variance_eq_sub hj).trans_le (sub_le_self _ (sq_nonneg _))

/-- The two estimates for the constant and nonconstant parts of the squared profile in (XY1). -/
theorem self_xy_one_variance_sq {f : 𝕋 → ℝ} (hf : Continuous f) (h : ∀ η, |f η| ≤ 1) :
    let m := ∫ η, f η ∂σ
    let n := ∫ η, f η ^ 2 ∂σ
    (∫ η, (f η ^ 2 - n) ^ 2 ∂σ) ≤ 4 * (∫ η, (f η - m) ^ 2 ∂σ) ∧
      (∫ η, (f η ^ 2) ^ 2 ∂σ) ≤ n := by
  intro m n
  have hm : |m| ≤ 1 := by
    calc
      _ ≤ ∫ η, |f η| ∂σ := abs_integral_le_integral_abs
      _ ≤ ∫ _ : 𝕋, (1 : ℝ) ∂σ :=
        integral_mono (integrable_sphere_of_continuous 5 _ hf.abs) (integrable_const _) h
      _ = 1 := by rw [integral_const, probReal_univ, one_smul]
  constructor
  · refine (xy_one_center (hf.pow 2) (m ^ 2)).trans ?_
    rw [← integral_const_mul]
    refine integral_mono
      (integrable_sphere_of_continuous 5 _ (((hf.pow 2).sub continuous_const).pow 2))
      (integrable_sphere_of_continuous 5 _ (continuous_const.mul ((hf.sub continuous_const).pow 2)))
      fun η => ?_
    have hu : |f η + m| ≤ 2 := (abs_add_le _ _).trans (by linarith only [h η, hm])
    have hs := pow_le_pow_left₀ (abs_nonneg _) hu 2
    rw [sq_abs, show (2 : ℝ) ^ 2 = 4 by norm_num] at hs
    change (f η ^ 2 - m ^ 2) ^ 2 ≤ 4 * (f η - m) ^ 2
    rw [sq_sub_sq, mul_pow]
    exact mul_le_mul_of_nonneg_right hs (sq_nonneg _)
  · refine integral_mono (integrable_sphere_of_continuous 5 _ ((hf.pow 2).pow 2))
      (integrable_sphere_of_continuous 5 _ (hf.pow 2)) fun η => ?_
    change (f η ^ 2) ^ 2 ≤ f η ^ 2
    rw [pow_two (f η ^ 2)]
    exact mul_le_of_le_one_left (sq_nonneg (f η))
      ((sq_le_one_iff_abs_le_one _).mpr (h η))

end HarmonicMap
