module

public import HarmonicMap.Defs.SelfFO
import Mathlib.Tactic.Linarith

/-!
# Interpolation of the odd average estimate

III.5D.4 of `main.tex`. Interpolate the original affine form before
taking pivots. At 0.20 the tabulated upper bound can first be reduced
to the exact value of the sum of the two profiles.
-/

public section

namespace HarmonicMap

/-- The seven knot inequalities and the final slope suffice for every nonnegative spread. -/
theorem self_fo_interpolate {g : ℝ} (hg : 0 ≤ g) (c m q : ℝ) (hq : 0 ≤ q)
    (hm : 13.12 * q ≤ m)
    (h₀ : 0 ≤ c + m * 0 - 1.2 * q)
    (h₁ : 0 ≤ c + m * 0.08 - 4.87 * q)
    (h₂ : 0 ≤ c + m * 0.125 - 6.35 * q)
    (h₃ : 0 ≤ c + m * 0.20 - 8.473 * q)
    (h₄ : 0 ≤ c + m * 0.40 - 12.8 * q)
    (h₅ : 0 ≤ c + m * 0.60 - 16.6 * q)
    (h₆ : 0 ≤ c + m * 1 - 23.4 * q) :
    0 ≤ c + m * g - (selfXOQ g + selfFOH g) * q := by
  have h₃' : 0 ≤ c + m * 0.20 - 466 / 55 * q := by linarith only [h₃, hq]
  unfold selfXOQ selfFOH
  rcases lt_or_ge g 0.08 with h | l₁
  · simp only [ite_eq_left h]
    linarith only [mul_nonneg (sub_nonneg.mpr h.le) h₀, mul_nonneg hg h₁]
  simp only [ite_eq_right l₁.not_gt]
  rcases lt_or_ge g 0.125 with h | l₂
  · simp only [ite_eq_left h]
    linarith only [mul_nonneg (sub_nonneg.mpr h.le) h₁, mul_nonneg (sub_nonneg.mpr l₁) h₂]
  simp only [ite_eq_right l₂.not_gt]
  rcases lt_or_ge g 0.20 with h | l₃
  · rw [ite_eq_left h, ite_eq_left (show g < 0.40 by linarith only [h])]
    linarith only [mul_nonneg (sub_nonneg.mpr h.le) h₂, mul_nonneg (sub_nonneg.mpr l₂) h₃']
  rw [ite_eq_right l₃.not_gt]
  rcases lt_or_ge g 0.40 with h | l₄
  · simp only [ite_eq_left h]
    linarith only [mul_nonneg (sub_nonneg.mpr h.le) h₃', mul_nonneg (sub_nonneg.mpr l₃) h₄]
  simp only [ite_eq_right l₄.not_gt]
  rcases lt_or_ge g 0.60 with h | l₅
  · rw [ite_eq_left h]
    linarith only [mul_nonneg (sub_nonneg.mpr h.le) h₄, mul_nonneg (sub_nonneg.mpr l₄) h₅]
  rw [ite_eq_right l₅.not_gt]
  rcases lt_or_ge g 1 with h | l₆
  · rw [ite_eq_left h]
    linarith only [mul_nonneg (sub_nonneg.mpr h.le) h₅, mul_nonneg (sub_nonneg.mpr l₅) h₆]
  rw [ite_eq_right l₆.not_gt]
  linarith only [h₆, mul_le_mul_of_nonneg_right hm (sub_nonneg.mpr l₆)]

end HarmonicMap
