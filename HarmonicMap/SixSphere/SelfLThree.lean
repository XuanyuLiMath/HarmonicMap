module

public import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# The scalar upper bounds from the positive diagonal comparison

III.1.15, `main.tex` lines 8059–8103, (L3). Clear the reciprocal and
complete the square directly at each of the two required thresholds.
-/

public section

namespace HarmonicMap

private theorem l_three_max {C b z : ℝ} (hc : 0 < C)
    (hz : 0 < 1 - 0.2407 * z)
    (h : (C - 1.6 + 0.2407 * b) ^ 2 < 4 * (0.2407 * C) * b) :
    z * (C - 1.6 / (1 - 0.2407 * z)) < b := by
  rw [mul_sub, ← mul_div_assoc, sub_lt_comm, lt_div_iff₀ hz]
  have hc' : 0 < 4 * (0.2407 * C) := by positivity
  apply lt_of_mul_lt_mul_left _ hc'.le
  linarith only [h, sq_nonneg (2 * 0.2407 * C * z - (C - 1.6 + 0.2407 * b))]

/-- **(L3)**. Here `Y` includes the pair-ratio term and the weighted
diagonal corrections, while `B` is the last, unscaled term of (J3). -/
theorem self_l_three {z d Y B : ℝ} (hz : 0 < z) (hz' : z ≤ 0.44) (hd : 0.25 ≤ d)
    (h : 1.6 / (1 - 0.2407 * z) - 1.8782 - 0.008 * z +
      (0.0023 + 0.308 * (21 * d / (9 + 23 * d))) * d / z - 0.0375 * d + Y / z + B ≤ 0) :
    (0 ≤ B → Y < 0.0227) ∧ (0.0067 ≤ B → Y < 0.0206) := by
  have hpos : 0 < 1 - 0.2407 * z := by linarith only [hz']
  have hd0 : 0 ≤ d := by linarith only [hd]
  have ha : 21 / 59 ≤ 21 * d / (9 + 23 * d) := by
    rw [le_div_iff₀ (by linarith only [hd])]
    linarith only [hd]
  have hbase : 0.02797 + 0.0375 * z * (d - 0.25) ≤
      (0.0023 + 0.308 * (21 * d / (9 + 23 * d))) * d := by
    linarith only [mul_le_mul_of_nonneg_right ha hd0, hd,
      mul_le_mul_of_nonneg_right hz' (sub_nonneg.mpr hd)]
  have hz2 := mul_le_mul_of_nonneg_left hz' hz.le
  have hmain : Y + 0.02797 + B * z ≤ z * (1.891095 - 1.6 / (1 - 0.2407 * z)) := by
    have hm := mul_le_mul_of_nonneg_left h hz.le
    have he (a : ℝ) : z * (a / z) = a := mul_div_cancel₀ _ hz.ne'
    rw [mul_add, mul_add, mul_sub, mul_add, he, he] at hm
    linarith only [hm, hz2, hbase]
  constructor
  · intro hB
    have hm := l_three_max (C := 1.891095) (b := 0.05067) (by norm_num) hpos (by norm_num)
    linarith only [hmain, hm, mul_nonneg hB hz.le]
  · intro hB
    have hm := l_three_max (C := 1.884395) (b := 0.04857) (by norm_num) hpos (by norm_num)
    linarith only [hmain, hm, mul_le_mul_of_nonneg_right hB hz.le]

end HarmonicMap
