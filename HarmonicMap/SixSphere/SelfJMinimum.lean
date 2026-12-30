module

public import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.Linarith

/-!
# Scalar minima for comparisons (J1) and (J2)

III.1.12, `main.tex` lines 7470–7542. The pair estimates enter only on the
indicated spread intervals. Clearing denominators reduces each comparison
to quadratic inequalities.
-/

public section

namespace HarmonicMap

/-- Comparison (J1) forces the spread bound (G6). -/
theorem self_j_one_minimum {d z R : ℝ} (hd : 0 ≤ d) (hd' : d ≤ 0.335)
    (hz : 0 < z) (hz' : z ≤ 0.50) (hR : 0 ≤ R)
    (hp : 0.30 ≤ d → d ≤ 0.312 → 0.17 < R)
    (hj : 1.38 / (1 - 0.2407 * z) - 1.6844 - 0.00689 * z +
      (0.0986 + 0.308 * (21 * d / (9 + 23 * d)) + 0.070 * R) * d / z -
      0.0348 * d ≤ 0.0015) : d < 0.30 := by
  by_contra! h
  -- Keeping one more digit here allows the uniform bound d ≤ .335 in the loss.
  have hm : 0.06968 / z ≤
      (0.0986 + 0.308 * (21 * d / (9 + 23 * d)) + 0.070 * R) * d / z := by
    rw [div_le_div_iff_of_pos_right hz]
    rcases le_total d 0.312 with hl | hu
    · have ha : 0.396 ≤ 21 * d / (9 + 23 * d) := by
        rw [le_div_iff₀ (by linarith only [hd])]
        linarith only [h]
      linarith only [h, mul_le_mul_of_nonneg_right ha hd,
        mul_le_mul_of_nonneg_right (hp h hl).le hd]
    · have ha : 0.405 ≤ 21 * d / (9 + 23 * d) := by
        rw [le_div_iff₀ (by linarith only [hd])]
        linarith only [hu]
      linarith only [hu, mul_le_mul_of_nonneg_right ha hd, mul_nonneg hR hd]
  have hw : 0 < 1 - 0.2407 * z := by linarith only [hz']
  have hb : 1.70101 < 1.38 / (1 - 0.2407 * z) + 0.06968 / z := by
    rw [div_add_div _ _ hw.ne' hz.ne', lt_div_iff₀ (mul_pos hw hz)]
    linarith only [sq_nonneg
      (2 * 1.70101 * 0.2407 * z - (1.70101 + 0.06968 * 0.2407 - 1.38))]
  linarith only [hj, hm, hb, hd', hz']

/-- Comparison (J2) after (G6) forces the normalized energy bound (G7). -/
theorem self_j_two_minimum {d z R : ℝ} (hd : 0 ≤ d) (hd' : d ≤ 0.30)
    (hz : 0 < z) (hz' : z ≤ 0.50) (hR : 0 ≤ R)
    (hp : 0.265 ≤ d → 0.14 < R)
    (hj : 2.04 / (1 - 0.2407 * z) - 2.1556 - 0.01053 * z +
      (-0.2823 + 0.308 * (21 * d / (9 + 23 * d)) + 0.0819 * R) * d / z -
      0.0416 * d ≤ 0.0051 + (1.5 / 8) * max (z - 0.44) 0) : z < 0.44 := by
  by_contra! h
  rw [max_eq_left (sub_nonneg.mpr h)] at hj
  have ha : -0.0448 ≤
      (-0.2823 + 0.308 * (21 * d / (9 + 23 * d)) + 0.0819 * R) * d := by
    rcases le_total d 0.265 with hl | hu
    · have hlower : 0.2823 * d - 0.0448 ≤ 0.308 * (21 * d / (9 + 23 * d)) * d := by
        rw [← mul_div_assoc, div_mul_eq_mul_div, le_div_iff₀ (by linarith only [hd])]
        linarith only [hl, mul_le_mul_of_nonneg_right hl hd]
      linarith only [hlower, mul_nonneg hR hd]
    · have hlower : (0.2823 - 0.0819 * 0.14) * d - 0.0448 ≤
          0.308 * (21 * d / (9 + 23 * d)) * d := by
        rw [← mul_div_assoc, div_mul_eq_mul_div, le_div_iff₀ (by linarith only [hd])]
        linarith only [hd', sq_nonneg (d - 0.30)]
      linarith only [hlower, mul_le_mul_of_nonneg_right (hp hu).le hd]
  have hm : -0.0448 / 0.44 ≤
      (-0.2823 + 0.308 * (21 * d / (9 + 23 * d)) + 0.0819 * R) * d / z := by
    rw [le_div_iff₀ hz]
    linarith only [ha, h]
  have hb : 0.0051 + (1.5 / 8) * (z - 0.44) + 2.1556 + 0.01053 * z +
      0.0448 / 0.44 + 0.0416 * 0.30 < 2.04 / (1 - 0.2407 * z) := by
    rw [lt_div_iff₀ (by linarith only [hz'])]
    linarith only [h, sq_nonneg (z - 0.44)]
  linarith only [hj, hm, hb, hd']

end HarmonicMap
