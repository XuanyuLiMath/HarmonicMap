module

public import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.IntegrationByParts
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum

/-!
# The interval integral for the radial reference

III.1.24, `main.tex` lines 9895–9908. Substitute the negative cosine
to evaluate the radial weight against the last-coordinate density.
-/

open Real

public section

namespace HarmonicMap

/-- Evaluation of the one-dimensional integral for the radial reference. -/
theorem self_radial_integral :
    15 / 16 * (∫ t in (-1 : ℝ)..1, Real.sqrt (1 - t ^ 2) * (1 - t ^ 2) ^ 2) =
      75 * π / 256 := by
  let g := fun t : ℝ => Real.sqrt (1 - t ^ 2) * (1 - t ^ 2) ^ 2
  have hg : Continuous g := by unfold g; fun_prop
  have h := intervalIntegral.integral_comp_mul_deriv (a := 0) (b := π)
    (f := fun x => -cos x) (f' := sin) (g := g)
    (fun x _ => by rw [← neg_neg (sin x)]; exact (hasDerivAt_cos x).neg)
    continuous_sin.continuousOn hg
  simp only [cos_zero, cos_pi, neg_neg] at h
  have hsin : (∫ t in (-1 : ℝ)..1, g t) = ∫ x in 0..π, sin x ^ (2 * 3) := by
    refine h.symm.trans (intervalIntegral.integral_congr fun x hx => ?_)
    rw [Set.uIcc_of_le pi_pos.le] at hx
    have he : 1 - cos x ^ 2 = sin x ^ 2 := (eq_sub_of_add_eq (sin_sq_add_cos_sq x)).symm
    simp only [Function.comp_apply, g, neg_sq, he, Real.sqrt_sq (sin_nonneg_of_mem_Icc hx)]
    ring
  change 15 / 16 * (∫ t in (-1 : ℝ)..1, g t) = _
  rw [hsin, integral_sin_pow_even]
  norm_num [Finset.prod_range_succ]
  ring

end HarmonicMap
