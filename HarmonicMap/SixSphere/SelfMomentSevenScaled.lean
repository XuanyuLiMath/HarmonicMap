module

public import HarmonicMap.SixSphere.SelfMomentSevenDirection
public import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Tactic.Ring

/-!
# Coordinates of the contracted even terms

III.3E.2 and III.3E.4, `main.tex` lines 13202–13223 and 13309–13339.
Pass from the six-dimensional norms in (M.3) to the scaled rows
used in (M.7) and bound the directions for the next pairings.
-/

open Finset

public section

namespace HarmonicMap

local notation "𝔽" => EuclideanSpace ℝ (Fin 6)

private theorem moment_seven_scale (b : 𝔽) (β : ℝ) :
    (∑ i, (β * b i) ^ 2) = (β * ‖b‖) ^ 2 := by
  simp only [mul_pow, ← mul_sum, PiLp.norm_sq_eq_of_L2, Real.norm_eq_abs, sq_abs]

/-- The exact normalization and direction bounds for the measured moments. -/
theorem self_moment_seven_scaled (a b : 𝔽) {β : ℝ} (hβ : 0 ≤ β)
    (hn : 12 * (β * ‖b‖) ^ 2 + 168 * (β * ‖a + (0.2 : ℝ) • b‖) ^ 2 = 1) :
    let w := fun i => β * b i
    let v := fun i => β * a i + 0.2 * w i
    let t := fun i => 0.6 * w i + 8 * v i
    let d := fun i => -0.5 * w i
    Real.sqrt (∑ i, w i ^ 2) = β * ‖b‖ ∧
    Real.sqrt (∑ i, v i ^ 2) = β * ‖a + (0.2 : ℝ) • b‖ ∧
    12 * (∑ i, w i ^ 2) + 168 * (∑ i, v i ^ 2) = 1 ∧
    Real.sqrt (∑ i, t i ^ 2) ≤ 0.642 ∧ Real.sqrt (∑ i, w i ^ 2) < 0.289 ∧
      Real.sqrt (∑ i, (8 * t i + 9 * d i) ^ 2) / 2 < 2.48 ∧
      Real.sqrt (∑ i, (8 * t i + 20 * d i) ^ 2) / 2 < 2.59 := by
  intro w v t d
  have hw : (∑ i, w i ^ 2) = (β * ‖b‖) ^ 2 := moment_seven_scale b β
  have hv : (∑ i, v i ^ 2) = (β * ‖a + (0.2 : ℝ) • b‖) ^ 2 := by
    rw [← moment_seven_scale]
    refine sum_congr rfl fun i _ => ?_
    simp only [v, w, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
    ring
  rw [← hw, ← hv] at hn
  exact ⟨by rw [hw, Real.sqrt_sq (mul_nonneg hβ (norm_nonneg _))],
    by rw [hv, Real.sqrt_sq (mul_nonneg hβ (norm_nonneg _))], hn,
    self_moment_seven_direction w v hn⟩

end HarmonicMap
