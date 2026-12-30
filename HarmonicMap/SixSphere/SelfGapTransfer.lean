module

public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import HarmonicMap.SixSphere.SelfGapVariance
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Tactic.NormNum

/-!
# Transfer of the weighted mean between adjacent radial powers

III.2D.1, `main.tex` lines 11588–11620. In (2D.2) and (Ax) the two
gaps use different weights. Factor the centering weight as the product
of the two functions whose squares give the adjacent moments.
-/

open MeasureTheory Set

public section

namespace HarmonicMap

private theorem transfer_mem {f : ℝ → ℝ} (hf : ContinuousOn f (Icc (-1) 1)) :
    MemLp f 2 (volume.restrict (Ioc (-1) 1)) := by
  apply (memLp_two_iff_integrable_sq
    ((hf.mono Ioc_subset_Icc_self).aestronglyMeasurable measurableSet_Ioc)).mpr
  exact (hf.pow 2).integrableOn_Icc.mono_set Ioc_subset_Icc_self

/-- The mean at power `n + 1` controls the squared distance at power `n + 2`
with the loss expressed in terms of the three consecutive moments. -/
theorem self_gap_transfer (n : ℕ) {f : ℝ → ℝ} (hf : ContinuousOn f (Icc (-1) 1))
    (c d : ℝ) :
    let w := fun (k : ℕ) (t : ℝ) => t ^ 2 * (1 - t ^ 2) ^ k
    let I := fun k => ∫ t in (-1 : ℝ)..1, w k t
    (∫ t in (-1 : ℝ)..1, w (n + 1) t * (f t - d)) = 0 →
      I (n + 1) ^ 2 * (∫ t in (-1 : ℝ)..1, w (n + 2) t * (f t - d) ^ 2) ≤
        I (n + 2) * I n * (∫ t in (-1 : ℝ)..1, w (n + 2) t * (f t - c) ^ 2) := by
  intro w I hm
  let μ := volume.restrict (Ioc (-1 : ℝ) 1)
  let s := fun t : ℝ => 1 - t ^ 2
  let h := fun t : ℝ => t * Real.sqrt (s t) ^ n
  let g := fun t : ℝ => h t * s t
  have hs : ContinuousOn s (Icc (-1) 1) := continuousOn_const.sub (continuousOn_id.pow 2)
  have ch : ContinuousOn h (Icc (-1) 1) := continuousOn_id.mul (hs.sqrt.pow n)
  have cg : ContinuousOn g (Icc (-1) 1) := ch.mul hs
  have ht : ∀ᵐ t ∂μ, t ∈ Ioc (-1) 1 := ae_restrict_mem measurableSet_Ioc
  have hh : (fun t => h t ^ 2) =ᵐ[μ] w n := by
    filter_upwards [ht] with t h₀
    have h₁ : 0 ≤ s t := sub_nonneg.mpr
      ((sq_le_one_iff_abs_le_one t).mpr (abs_le.mpr (Ioc_subset_Icc_self h₀)))
    unfold h
    rw [mul_pow, pow_right_comm, Real.sq_sqrt h₁]
  have hg : (fun t => g t ^ 2) =ᵐ[μ] w (n + 2) := by
    filter_upwards [hh] with t h₀
    change (h t * s t) ^ 2 = t ^ 2 * s t ^ (n + 2)
    rw [mul_pow, h₀, pow_add, ← mul_assoc]
  have hhg : (fun t => h t * g t) =ᵐ[μ] w (n + 1) := by
    filter_upwards [hh] with t h₀
    change h t * (h t * s t) = t ^ 2 * s t ^ (n + 1)
    rw [← mul_assoc, ← sq, h₀, pow_succ (s t) n, ← mul_assoc]
  have hab : (-1 : ℝ) ≤ 1 := by norm_num
  have he : (∫ t, h t * (g t * (f t - d)) ∂μ) = 0 := by
    rw [intervalIntegral.integral_of_le hab] at hm
    refine (integral_congr_ae ?_).trans hm
    filter_upwards [hhg] with t h₀
    rw [← mul_assoc, h₀]
  have hv (x : ℝ) : (∫ t, g t ^ 2 * (f t - x) ^ 2 ∂μ) =
      ∫ t, w (n + 2) t * (f t - x) ^ 2 ∂μ := by
    refine integral_congr_ae ?_
    filter_upwards [hg] with t h₀
    rw [h₀]
  have H := self_gap_weighted (f := f) (w := h) (g := g) c d
    (transfer_mem (cg.mul (hf.sub continuousOn_const))) (transfer_mem ch) (transfer_mem cg) he
  rw [integral_congr_ae hhg, integral_congr_ae hg, integral_congr_ae hh, hv, hv] at H
  simpa only [I, intervalIntegral.integral_of_le hab, μ] using H

end HarmonicMap
