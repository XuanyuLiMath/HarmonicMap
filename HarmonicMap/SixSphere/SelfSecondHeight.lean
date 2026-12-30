module

public import HarmonicMap.SixSphere.SelfHeightChord
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-!
# Row II heights at zero spread

III.1.8, `main.tex` lines 6447–6504. Above 1.20 the row I chords
suffice after removing their spread term and multiplying by 1.4.
The new endpoint at 0.94 and the constant upper bound below it
follow by clearing denominators in the first branch of (23).
-/

public section

namespace HarmonicMap

private theorem second_height_fraction {z r : ℝ} (hz : z ≤ 1.20)
    (h : 0.06667 * z ≤ (r / 1.4 - (0.3818 + 0.00558 * z)) *
      ((1 - 0.241 * z) * (1 - 8 * z / 27))) :
    1.4 * (0.3818 + 0.00558 * z + 0.02509 * max (z / 1.8 - 1) 0 +
      0.06667 / (1 - 0.241 * z) * min (z / (1 - 8 * z / 27)) 3.858) ≤ r := by
  have hc : 0 < 1 - 0.241 * z := by linarith only [hz]
  have hb : 0 < 1 - 8 * z / 27 := by linarith only [hz]
  have hm : z / 1.8 - 1 ≤ 0 := by
    rw [sub_nonpos, div_le_one (by norm_num : (0 : ℝ) < 1.8)]
    linarith only [hz]
  have hh := (div_le_iff₀ (mul_pos hc hb)).mpr h
  rw [← div_mul_div_comm] at hh
  have hp := mul_le_mul_of_nonneg_left (min_le_left (z / (1 - 8 * z / 27)) 3.858)
    (div_nonneg (by norm_num : (0 : ℝ) ≤ 0.06667) hc.le)
  rw [max_eq_right hm, mul_comm, ← le_div_iff₀ (by norm_num : (0 : ℝ) < 1.4)]
  linarith only [hp, hh]

/-- The four chords in the zero-spread column of the row II table. -/
theorem self_second_height_chord {z : ℝ} (hz : 0.94 ≤ z) (hz' : z ≤ 2.323) :
    let H := fun y : ℝ => 1.4 * (0.3818 + 0.00558 * y + 0.02509 * max (y / 1.8 - 1) 0 +
      0.06667 / (1 - 0.241 * y) * min (y / (1 - 8 * y / 27)) 3.858)
    (z ≤ 1.20 → H z ≤ (1.20 - z) / 0.26 * 0.700 + (z - 0.94) / 0.26 * 0.790) ∧
    (1.20 ≤ z → z ≤ 1.50 → H z ≤ (1.50 - z) / 0.30 * 0.790 + (z - 1.20) / 0.30 * 0.943) ∧
    (1.50 ≤ z → z ≤ 1.80 → H z ≤ (1.80 - z) / 0.30 * 0.943 + (z - 1.50) / 0.30 * 1.186) ∧
    (1.80 ≤ z → H z ≤ (2.323 - z) / 0.523 * 1.186 + (z - 1.80) / 0.523 * 1.383) := by
  intro H
  obtain ⟨-, -, h₁, h₂, h₃⟩ := self_height_chord (by linarith only [hz] : 0.60 ≤ z) hz'
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro hb
    apply second_height_fraction hb
    field_simp
    linarith only [hz, hb, mul_nonneg (sub_nonneg.mpr hz) (sub_nonneg.mpr hb),
      mul_nonneg (sub_nonneg.mpr hz) (sq_nonneg (1.20 - z))]
  · intro ha hb
    have h := h₁ ha hb
    unfold H
    rw [show (0.30 : ℝ) = 3 / 10 by norm_num, div_div_eq_mul_div, div_div_eq_mul_div] at h ⊢
    linarith only [ha, hb, h]
  · intro ha hb
    have h := h₂ ha hb
    unfold H
    rw [show (0.30 : ℝ) = 3 / 10 by norm_num, div_div_eq_mul_div, div_div_eq_mul_div] at h ⊢
    linarith only [ha, hb, h]
  · intro ha
    have h := h₃ ha
    unfold H
    rw [show (0.523 : ℝ) = 523 / 1000 by norm_num, div_div_eq_mul_div, div_div_eq_mul_div] at h ⊢
    linarith only [ha, hz', h]

/-- The height used after excluding the interval starting at 0.94. -/
theorem self_second_height_low {z : ℝ} (hz : 0 ≤ z) (hz' : z ≤ 0.94) :
    let H := fun y : ℝ => 1.4 * (0.3818 + 0.00558 * y + 0.02509 * max (y / 1.8 - 1) 0 +
      0.06667 / (1 - 0.241 * y) * min (y / (1 - 8 * y / 27)) 3.858)
    H (max 0.60 z) ≤ 0.700 := by
  intro H
  let y := max 0.60 z
  have hy : 0 ≤ y := hz.trans (le_max_right _ _)
  have hy' : y ≤ 0.94 := max_le (by norm_num) hz'
  apply second_height_fraction (hy'.trans (by norm_num))
  field_simp
  linarith only [hy, hy', sq_nonneg (y - 0.94),
    mul_nonneg (sq_nonneg y) (sub_nonneg.mpr hy')]

end HarmonicMap
