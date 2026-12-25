module

public import P2.Work_tint
public import P2.Work_integ

/-!
# II.C.1: integrability of the reference weight `P(t) = (1+μt)^{-9/2}`

`main.tex` lines 3510–3516.  Integrability on `(0,∞)` of `P` and of `h·P` with `h = 1/(1+x_i t)`,
used in the Chebyshev comparison, together with `∫ P = 2/(7μ)`.
-/

open MeasureTheory Real Filter Topology Set
open scoped ContDiff

@[expose] public section

namespace HarmonicMap

variable {x : Fin 7 → ℝ}

/-- `(1+μt)^{-9/2}` is integrable on `(0,∞)` for `μ > 0`. -/
theorem integrable_P {μ : ℝ} (hμ : 0 < μ) :
    IntegrableOn (fun t => (1 + μ * t) ^ (-(9:ℝ)/2)) (Ioi 0) := by
  refine (integrable_decay32 hμ).mono' ?_ ?_
  · refine ContinuousOn.aestronglyMeasurable (ContinuousOn.rpow_const
      ((continuous_const.add (continuous_const.mul continuous_id)).continuousOn) ?_)
      measurableSet_Ioi
    intro t ht; exact Or.inl (by nlinarith [mul_pos hμ (show (0:ℝ) < t from ht)] : _ ≠ _)
  · filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
    have ht0 : (0:ℝ) < t := ht
    have hMt : (1:ℝ) ≤ 1 + μ * t := by nlinarith [mul_pos hμ ht0]
    rw [Real.norm_eq_abs, abs_of_nonneg (by positivity)]
    exact Real.rpow_le_rpow_of_exponent_le hMt (by norm_num)

/-- `(1+x_i t)⁻¹ (1+μt)^{-9/2}` is integrable on `(0,∞)`. -/
theorem integrable_hP (i : Fin 7) {μ : ℝ} (hμ : 0 < μ) (hxi : 0 ≤ x i) :
    IntegrableOn (fun t => (1 + x i * t)⁻¹ * (1 + μ * t) ^ (-(9:ℝ)/2)) (Ioi 0) := by
  refine (integrable_P hμ).mono' ?_ ?_
  · refine ContinuousOn.aestronglyMeasurable (ContinuousOn.mul ?_ (ContinuousOn.rpow_const
      ((continuous_const.add (continuous_const.mul continuous_id)).continuousOn) ?_))
      measurableSet_Ioi
    · refine ContinuousOn.inv₀
        (continuous_const.add (continuous_const.mul continuous_id)).continuousOn ?_
      intro t ht
      exact ne_of_gt (by have ht0 : (0:ℝ) < t := ht; nlinarith [mul_nonneg hxi ht0.le])
    · intro t ht; exact Or.inl (by nlinarith [mul_pos hμ (show (0:ℝ) < t from ht)] : _ ≠ _)
  · filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
    have ht0 : (0:ℝ) < t := ht
    have hxe : (1:ℝ) ≤ 1 + x i * t := by nlinarith [mul_nonneg hxi ht0.le]
    have hPnn : (0:ℝ) ≤ (1 + μ * t) ^ (-(9:ℝ)/2) :=
      Real.rpow_nonneg (by nlinarith [mul_pos hμ ht0]) _
    rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (by positivity) hPnn)]
    have hinv : (1 + x i * t)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ hxe
    calc (1 + x i * t)⁻¹ * (1 + μ * t) ^ (-(9:ℝ)/2)
        ≤ 1 * (1 + μ * t) ^ (-(9:ℝ)/2) := mul_le_mul_of_nonneg_right hinv hPnn
      _ = (1 + μ * t) ^ (-(9:ℝ)/2) := one_mul _

end HarmonicMap
