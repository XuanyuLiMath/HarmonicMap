module

public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# The radial moment recurrence

III.2A.1, `main.tex` lines 10425–10445. The derivative of
`z (1 - z²)^(j/2 + 3)` is bounded above on the open interval.
Subtracting it from a constant gives a nonnegative derivative,
which proves integrability even when the lower power is singular.
-/

open MeasureTheory Set

public section

namespace HarmonicMap

private theorem angular_derivative_integrable {F D : ℝ → ℝ} {C : ℝ}
    (hc : Continuous F) (hd : ∀ z ∈ Ioo (-1 : ℝ) 1, HasDerivAt F (D z) z)
    (hu : ∀ z ∈ Ioo (-1 : ℝ) 1, D z ≤ C) :
    IntervalIntegrable D volume (-1) 1 := by
  have hi : IntervalIntegrable (fun z => C - D z) volume (-1) 1 := by
    rw [intervalIntegrable_iff_integrableOn_Ioc_of_le (by norm_num : (-1 : ℝ) ≤ 1)]
    refine intervalIntegral.integrableOn_deriv_of_nonneg
      (g := fun z => C * z - F z) ((continuous_const.mul continuous_id).sub hc).continuousOn
      (fun z hz => ?_) (fun z hz => sub_nonneg.mpr (hu z hz))
    exact (((hasDerivAt_id' z).const_mul C).sub (hd z hz)).congr_deriv (by rw [mul_one])
  have hi' : IntervalIntegrable (fun _ => C) volume (-1) 1 := intervalIntegrable_const
  simpa only [sub_sub_cancel] using hi'.sub hi

/-- The radial powers are integrable for every real exponent above `-6`,
and raising the exponent by two multiplies the moment by `(6+j)/(7+j)`. -/
theorem self_angular_recurrence {j : ℝ} (hj : -6 < j) :
    IntervalIntegrable (fun z : ℝ => (1 - z ^ 2) ^ (j / 2 + 2)) volume (-1) 1 ∧
      (∫ z in (-1 : ℝ)..1, (1 - z ^ 2) ^ (j / 2 + 3)) =
        (6 + j) / (7 + j) * ∫ z in (-1 : ℝ)..1, (1 - z ^ 2) ^ (j / 2 + 2) := by
  let L := fun z : ℝ => (1 - z ^ 2) ^ (j / 2 + 2)
  let U := fun z : ℝ => (1 - z ^ 2) ^ (j / 2 + 3)
  let F := fun z => z * U z
  let D := fun z => (7 + j) * U z - (6 + j) * L z
  have ha : 0 < j / 2 + 3 := by linarith
  have h₆ : 0 < 6 + j := by linarith
  have h₇ : 0 < 7 + j := by linarith
  have hbase (z : ℝ) (hz : z ∈ Ioo (-1 : ℝ) 1) : 0 < 1 - z ^ 2 := by
    linarith only [mul_pos (sub_pos.mpr hz.2) (sub_pos.mpr hz.1)]
  have hU : Continuous U :=
    (continuous_const.sub (continuous_id.pow 2)).rpow_const (fun _ => Or.inr ha.le)
  have hF : Continuous F := continuous_id.mul hU
  have hd (z : ℝ) (hz : z ∈ Ioo (-1 : ℝ) 1) : HasDerivAt F (D z) z := by
    have h := ((hasDerivAt_pow 2 z).const_sub 1).rpow_const
      (p := j / 2 + 3) (Or.inl (hbase z hz).ne')
    refine ((hasDerivAt_id' z).mul h).congr_deriv ?_
    have he : (1 - z ^ 2) ^ (j / 2 + 3) = (1 - z ^ 2) ^ (j / 2 + 2) * (1 - z ^ 2) := by
      rw [show j / 2 + 3 = j / 2 + 2 + 1 by ring, Real.rpow_add_one (hbase z hz).ne']
    unfold D L U
    rw [show j / 2 + 3 - 1 = j / 2 + 2 by ring, he]
    norm_num
    ring
  have hiD : IntervalIntegrable D volume (-1) 1 := by
    refine angular_derivative_integrable (C := 7 + j) hF hd fun z hz => ?_
    have hu : U z ≤ 1 := Real.rpow_le_one (hbase z hz).le (sub_le_self _ (sq_nonneg z)) ha.le
    have hl : 0 ≤ L z := Real.rpow_nonneg (hbase z hz).le _
    exact (sub_le_self _ (mul_nonneg h₆.le hl)).trans (mul_le_of_le_one_right h₇.le hu)
  have hiU : IntervalIntegrable U volume (-1) 1 := hU.intervalIntegrable _ _
  have hiL : IntervalIntegrable L volume (-1) 1 := by
    have hi := ((hiU.const_mul (7 + j)).sub hiD).div_const (6 + j)
    simpa only [D, sub_sub_cancel, mul_div_cancel_left₀ _ h₆.ne'] using hi
  refine ⟨hiL, ?_⟩
  have hi := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le
    (by norm_num : (-1 : ℝ) ≤ 1) hF.continuousOn hd hiD
  have he : F 1 - F (-1) = 0 := by norm_num [F, U, Real.zero_rpow ha.ne']
  unfold D at hi
  rw [he, intervalIntegral.integral_sub (hiU.const_mul _) (hiL.const_mul _),
    intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul] at hi
  rw [div_mul_eq_mul_div, eq_div_iff h₇.ne', mul_comm]
  exact sub_eq_zero.mp hi

end HarmonicMap
