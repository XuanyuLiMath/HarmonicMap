module

public import Mathlib.Analysis.SpecialFunctions.Sqrt
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# The one-sided cap correction in (XY)

III.4C.1, `main.tex` lines 14583–14591. Write the primitive in
the radius and use its continuity at the pole.
-/

open MeasureTheory Set

public section

namespace HarmonicMap

/-- Exact weighted integral on the cap of radius three fifths. -/
theorem self_xy_cap_integral :
    (∫ z in (0.8 : ℝ)..1, z * (1 - z ^ 2) ^ 2 * (1 - Real.sqrt (1 - z ^ 2) / 0.6)) =
      0.6 ^ 6 / 42 := by
  let r := fun z : ℝ => Real.sqrt (1 - z ^ 2)
  let P := fun z => r z ^ 7 / (7 * 0.6) - r z ^ 6 / 6
  let g := fun z : ℝ => z * (1 - z ^ 2) ^ 2 * (1 - r z / 0.6)
  have cr : Continuous r := (continuous_const.sub (continuous_id.pow 2)).sqrt
  have cp : Continuous P := ((cr.pow 7).div_const _).sub ((cr.pow 6).div_const _)
  have cg : Continuous g :=
    (continuous_id.mul ((continuous_const.sub (continuous_id.pow 2)).pow 2)).mul
      (continuous_const.sub (cr.div_const _))
  have hd (z : ℝ) (hz : z ∈ Ioo (0.8 : ℝ) 1) : HasDerivAt P (g z) z := by
    have hs : 0 < 1 - z ^ 2 := by
      linarith only [mul_pos (sub_pos.mpr hz.2) (show 0 < 1 + z by linarith only [hz.1])]
    have hr : 0 < r z := Real.sqrt_pos.mpr hs
    have hr₂ : r z ^ 2 = 1 - z ^ 2 := Real.sq_sqrt hs.le
    have dr : HasDerivAt r (-z / r z) z := by
      refine (((hasDerivAt_pow 2 z).const_sub 1).sqrt hs.ne').congr_deriv ?_
      unfold r
      norm_num
      ring
    refine (((dr.pow 7).div_const _).sub ((dr.pow 6).div_const _)).congr_deriv ?_
    unfold g
    rw [← hr₂]
    norm_num
    field_simp
    ring
  have h₀ : r 0.8 = 0.6 := by
    unfold r
    rw [show (1 : ℝ) - 0.8 ^ 2 = 0.6 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
  have h₁ : r 1 = 0 := by norm_num [r]
  refine (intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le
    (by norm_num : (0.8 : ℝ) ≤ 1) cp.continuousOn hd (cg.intervalIntegrable _ _)).trans ?_
  simp only [P, h₀, h₁]
  norm_num

end HarmonicMap
