module

public import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity

/-!
# Two-axis trial in (L3)

In `main.tex` III.1.15 use the uniform lower bound `0.12` for the
reciprocal term in `f`. Once the product `b * p` reaches `0.05`,
multiplication by `w` reduces the estimate to a concave quadratic on
`[5 / 14, 0.45]`.
-/

public section

namespace HarmonicMap

/-- Lower bound for the diagonal adjustment on the two smallest axes. -/
theorem self_l_three_two {b : ℝ} (hb : 0.2679 ≤ b) (hb' : b ≤ 0.65) :
    let p := min 0.14 (0.05 / b)
    let w := min b 0.45
    let f := (1 - w) * (1.14 + 0.176 / (1 + w))
    let Y := 0.476 * (b * p) ^ 2 + b * p * (f - (1.731 + 1.631 * w) * p)
    0.0221 ≤ Y := by
  intro p w f Y
  have hb₀ : 0 < b := by linarith only [hb]
  have hp : 0.05 / 0.65 ≤ p :=
    le_min (by norm_num) (div_le_div_of_nonneg_left (by norm_num) hb₀ hb')
  have hp₀ : 0 ≤ p := (by norm_num : (0 : ℝ) ≤ 0.05 / 0.65).trans hp
  have hw₀ : 0 < w := lt_min hb₀ (by norm_num)
  have hw : w ≤ 0.45 := min_le_right _ _
  have hf : (1 - w) * 1.26 ≤ f := by
    have h : 0.12 ≤ 0.176 / (1 + w) := by
      rw [le_div_iff₀ (by positivity)]
      linarith only [hw]
    exact mul_le_mul_of_nonneg_left (by linarith only [h]) (by linarith only [hw])
  unfold Y
  rcases le_total b (5 / 14) with h | h
  · have hwp : w = b := min_eq_left (by linarith only [h])
    have hpp : p = 0.14 := min_eq_left ((le_div_iff₀ hb₀).mpr (by linarith only [h]))
    rw [hwp] at hf
    rw [hwp, hpp]
    linarith only [hb, h, mul_le_mul_of_nonneg_left hf hb₀.le,
      mul_nonneg (sub_nonneg.mpr hb) (sub_nonneg.mpr h)]
  · have hbp : b * p = 0.05 := by
      unfold p
      rw [min_eq_right ((div_le_iff₀ hb₀).mpr (by linarith only [h])), mul_div_cancel₀ _ hb₀.ne']
    have hw' : 5 / 14 ≤ w := le_min h (by norm_num)
    have hwp : w * p ≤ 0.05 := (mul_le_mul_of_nonneg_right (min_le_left b 0.45) hp₀).trans_eq hbp
    rw [hbp]
    apply le_of_mul_le_mul_left _ hw₀
    linarith only [hw, hw', mul_le_mul_of_nonneg_left hf hw₀.le,
      mul_le_mul_of_nonneg_left hwp (show 0 ≤ 1.731 + 1.631 * w by positivity),
      mul_nonneg (sub_nonneg.mpr hw') (sub_nonneg.mpr hw)]

end HarmonicMap
