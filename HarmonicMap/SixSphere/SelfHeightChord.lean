module

public import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-!
# Chords for the upper bound on H at spread 0.75

III.1.8, `main.tex` lines 6278–6297 and 6338–6364. Up through 1.80
the first fraction in the minimum gives the upper bound. Clearing the
denominators leaves a cubic on each interval [a,b]. The endpoint gaps,
(z-a)(b-z) and (z-a)(b-z)² suffice to bound that cubic. On the final
interval the constant 3.858 gives a quadratic instead.
-/

public section

namespace HarmonicMap

private theorem height_first_fraction {z r : ℝ} (hz : z ≤ 1.80)
    (h : 0.06667 * z ≤ (r - (0.3818 + 0.00558 * z + 0.03357 * 0.75)) *
      ((1 - 0.241 * z) * (1 - 8 * z / 27))) :
    0.3818 + 0.00558 * z + 0.02509 * max (z / 1.8 - 1) 0 +
      0.06667 / (1 - 0.241 * z) * min (z / (1 - 8 * z / 27)) 3.858 + 0.03357 * 0.75 ≤ r := by
  have hc : 0 < 1 - 0.241 * z := by linarith only [hz]
  have hb : 0 < 1 - 8 * z / 27 := by linarith only [hz]
  have hm : z / 1.8 - 1 ≤ 0 := by
    rw [sub_nonpos, div_le_one (by norm_num : (0 : ℝ) < 1.8)]
    linarith only [hz]
  have hh := (div_le_iff₀ (mul_pos hc hb)).mpr h
  rw [← div_mul_div_comm] at hh
  have hp := mul_le_mul_of_nonneg_left (min_le_left (z / (1 - 8 * z / 27)) 3.858)
    (div_nonneg (by norm_num : (0 : ℝ) ≤ 0.06667) hc.le)
  rw [max_eq_right hm]
  linarith only [hp, hh]

/-- Row I, the five chords between the rounded heights in the table after (23). -/
theorem self_height_chord {z : ℝ} (hz : 0.60 ≤ z) (hz' : z ≤ 2.323) :
    let H := fun y : ℝ => 0.3818 + 0.00558 * y + 0.02509 * max (y / 1.8 - 1) 0 +
      0.06667 / (1 - 0.241 * y) * min (y / (1 - 8 * y / 27)) 3.858 + 0.03357 * 0.75
    (z ≤ 0.90 → H z ≤ (0.90 - z) / 0.30 * 0.468 + (z - 0.60) / 0.30 * 0.518) ∧
    (0.90 ≤ z → z ≤ 1.20 → H z ≤ (1.20 - z) / 0.30 * 0.518 + (z - 0.90) / 0.30 * 0.589) ∧
    (1.20 ≤ z → z ≤ 1.50 → H z ≤ (1.50 - z) / 0.30 * 0.589 + (z - 1.20) / 0.30 * 0.698) ∧
    (1.50 ≤ z → z ≤ 1.80 → H z ≤ (1.80 - z) / 0.30 * 0.698 + (z - 1.50) / 0.30 * 0.872) ∧
    (1.80 ≤ z → H z ≤ (2.323 - z) / 0.523 * 0.872 + (z - 1.80) / 0.523 * 1.013) := by
  intro H
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro hb
    apply height_first_fraction (hb.trans (by norm_num))
    field_simp
    linarith only [hz, hb, mul_nonneg (sub_nonneg.mpr hz) (sub_nonneg.mpr hb),
      mul_nonneg (sub_nonneg.mpr hz) (sq_nonneg (0.90 - z))]
  · intro ha hb
    apply height_first_fraction (hb.trans (by norm_num))
    field_simp
    linarith only [ha, hb, mul_nonneg (sub_nonneg.mpr ha) (sub_nonneg.mpr hb),
      mul_nonneg (sub_nonneg.mpr ha) (sq_nonneg (1.20 - z))]
  · intro ha hb
    apply height_first_fraction (hb.trans (by norm_num))
    field_simp
    linarith only [ha, hb, mul_nonneg (sub_nonneg.mpr ha) (sub_nonneg.mpr hb),
      mul_nonneg (sub_nonneg.mpr ha) (sq_nonneg (1.50 - z))]
  · intro ha hb
    apply height_first_fraction hb
    field_simp
    linarith only [ha, hb, mul_nonneg (sub_nonneg.mpr ha) (sub_nonneg.mpr hb),
      mul_nonneg (sub_nonneg.mpr ha) (sq_nonneg (1.80 - z))]
  · intro ha
    have hc : 0 < 1 - 0.241 * z := by linarith only [hz']
    have hm : 0 ≤ z / 1.8 - 1 := by
      rw [sub_nonneg, one_le_div (by norm_num : (0 : ℝ) < 1.8)]
      linarith only [ha]
    have hp := mul_le_mul_of_nonneg_left (min_le_right (z / (1 - 8 * z / 27)) 3.858)
      (div_nonneg (by norm_num : (0 : ℝ) ≤ 0.06667) hc.le)
    have h : 0.06667 / (1 - 0.241 * z) * 3.858 ≤
        (2.323 - z) / 0.523 * 0.872 + (z - 1.80) / 0.523 * 1.013 -
        (0.3818 + 0.00558 * z + 0.02509 * (z / 1.8 - 1) + 0.03357 * 0.75) := by
      rw [div_mul_eq_mul_div, div_le_iff₀ hc]
      field_simp
      linarith only [ha, hz', mul_nonneg (sub_nonneg.mpr ha) (sub_nonneg.mpr hz')]
    unfold H
    rw [max_eq_left hm]
    linarith only [hp, h]

/-- Denominator lower bounds for the three spread increments following the table. -/
theorem self_height_lower {z : ℝ} (hz : 0.60 ≤ z) (hz' : z ≤ 2.323) :
    let H := fun y : ℝ => 0.3818 + 0.00558 * y + 0.02509 * max (y / 1.8 - 1) 0 +
      0.06667 / (1 - 0.241 * y) * min (y / (1 - 8 * y / 27)) 3.858 + 0.03357 * 0.75
    6.62 ≤ 12 * H z + 2.04 - 0.242 * 0.75 ∧
    (1.20 ≤ z → 8.91 ≤ 12 * H z + 2.04 - 0.242 * 0.75) ∧
    (1.50 ≤ z → 10.20 ≤ 12 * H z + 2.04 - 0.242 * 0.75) := by
  intro H
  have hc : 0 < 1 - 0.241 * z := by linarith only [hz']
  have hb : 0 < 1 - 8 * z / 27 := by linarith only [hz']
  have hz0 : 0 ≤ z := by linarith only [hz]
  have mono {a : ℝ} (ha : 0 ≤ a) (haz : a ≤ z) :
      12 * H a + 2.04 - 0.242 * 0.75 ≤ 12 * H z + 2.04 - 0.242 * 0.75 := by
    have hm : max (a / 1.8 - 1) 0 ≤ max (z / 1.8 - 1) 0 :=
      max_le_max_right _ (sub_le_sub (div_le_div_of_nonneg_right haz (by norm_num)) le_rfl)
    have hi : 0.06667 / (1 - 0.241 * a) ≤ 0.06667 / (1 - 0.241 * z) :=
      div_le_div_of_nonneg_left (by norm_num) hc (by linarith only [haz])
    have hj : a / (1 - 8 * a / 27) ≤ z / (1 - 8 * z / 27) :=
      div_le_div₀ hz0 haz hb (by linarith only [haz])
    have hp := mul_le_mul hi (min_le_min_right 3.858 hj)
      (le_min (div_nonneg ha (by linarith only [hb, haz])) (by norm_num))
      (div_nonneg (by norm_num) hc.le)
    unfold H
    linarith only [hm, hp, haz]
  refine ⟨le_trans ?_ (mono (by norm_num) hz), fun ha => le_trans ?_ (mono (by norm_num) ha),
    fun ha => le_trans ?_ (mono (by norm_num) ha)⟩ <;> norm_num [H, min_def, max_def]

end HarmonicMap
