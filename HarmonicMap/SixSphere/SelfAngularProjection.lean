module

public import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
public import Mathlib.Analysis.InnerProductSpace.Basic
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Projection on the constant and zonal modes

III.2A.1, `main.tex` lines 10495–10516. The two vanishing moments
characterize the orthogonal projection onto the affine functions of
squared height. The calculation is vector valued, so it applies to the
strong components and to the weak component separately.
-/

open MeasureTheory

public section

namespace HarmonicMap

/-- The projected field matches the mean and the centered moment. The
nonconstant term has exactly three sixteenths of the squared moment norm. -/
theorem self_angular_projection {α V : Type*} [MeasurableSpace α]
    [NormedAddCommGroup V] [InnerProductSpace ℝ V] [CompleteSpace V]
    {ν : Measure α} [IsProbabilityMeasure ν] (q : α → ℝ)
    (iq : Integrable q ν) (iqq : Integrable (fun z => q z * q z) ν)
    (hq : (∫ z, q z ∂ν) = 0) (hqq : (∫ z, q z * q z ∂ν) = 4 / 147)
    (U : α → V) (iu : Integrable U ν) (iqu : Integrable (fun z => q z • U z) ν) :
    let m := ∫ z, U z ∂ν
    let b := (14 : ℝ) • (∫ z, q z • U z ∂ν)
    let P := fun z => m + (21 / 8 * q z) • b
    (∫ z, U z - P z ∂ν) = 0 ∧ (∫ z, q z • (U z - P z) ∂ν) = 0 ∧
      (∫ z, ‖P z - m‖ ^ 2 ∂ν) = 3 / 16 * ‖b‖ ^ 2 := by
  intro m b P
  let c := (21 / 8 : ℝ) • b
  have he (z) : P z = m + q z • c := by
    unfold P c
    rw [mul_comm (21 / 8 : ℝ) (q z), mul_smul]
  have ip : Integrable (fun z => m + q z • c) ν :=
    (integrable_const _).add (iq.smul_const c)
  have iqp : Integrable (fun z => q z • m + (q z * q z) • c) ν :=
    (iq.smul_const _).add (iqq.smul_const _)
  refine ⟨?_, ?_, ?_⟩
  · simp only [he]
    rw [integral_sub iu ip, integral_add (integrable_const _) (iq.smul_const _),
      integral_smul_const, hq, zero_smul, add_zero, integral_const, probReal_univ, one_smul]
    exact sub_self m
  · simp only [he, smul_sub, smul_add, smul_smul]
    rw [integral_sub iqu iqp, integral_add (iq.smul_const _) (iqq.smul_const _),
      integral_smul_const, integral_smul_const, hq, hqq, zero_smul, zero_add]
    unfold c b
    rw [smul_smul, smul_smul]
    norm_num
  · simp only [he, add_sub_cancel_left, norm_smul, mul_pow, Real.norm_eq_abs, sq_abs]
    rw [integral_mul_const, show (∫ z, q z ^ 2 ∂ν) = 4 / 147 by simpa only [sq] using hqq]
    unfold c
    rw [norm_smul, mul_pow, Real.norm_eq_abs, sq_abs]
    ring

end HarmonicMap
