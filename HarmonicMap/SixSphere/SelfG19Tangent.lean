module

public import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.Linarith

/-!
# The two quadratic estimates for (G19)

III.1.27, `main.tex` lines 10333–10365. After clearing the positive
denominators, the right side is controlled by three squares. For the
lower bound retain the exact slope at one sixth before rounding in
opposite directions on the two sides of the tangent point.
-/

public section

namespace HarmonicMap

/-- Quadratic upper bound for the right side of the final scalar calculation. -/
theorem self_g_nineteen_rhs {z : ℝ} (hz : 0 ≤ z) (hz' : z ≤ 0.388) :
    z * (1.87155 + 0.02541 * z - 1.60 / (1 - 0.2407 * z)) - 0.0129 <
      0.03394 - 0.375 * (z - 0.33) ^ 2 := by
  have hd : 0 < 1 - 0.2407 * z := by linarith only [hz']
  have h : (z * (1.87155 + 0.02541 * z) - 0.0129 - (0.03394 - 0.375 * (z - 0.33) ^ 2)) *
      (1 - 0.2407 * z) < z * 1.60 := by
    linarith only [mul_nonneg hz (sq_nonneg (z - 0.33)),
      sq_nonneg (z - 0.332), sq_nonneg (z - 0.333)]
  rw [← lt_div_iff₀ hd, mul_div_assoc] at h
  linarith only [h]

/-- The tangent at one sixth with its quadratic remainder on the full interval. -/
theorem self_g_nineteen_tangent {d : ℝ} (hd : 0 ≤ d) (hd' : d ≤ 0.226) :
    0.0129 + (0.084 * (131 / 77) - 0.0066) * (d - 1 / 6) + 0.18 * (d - 1 / 6) ^ 2 ≤
      (0.308 * (21 * d / (9 + 23 * d)) - 0.0066) * d := by
  rw [sub_mul _ _ d, ← mul_div_assoc (0.308 : ℝ), div_mul_eq_mul_div _ _ d,
    le_sub_iff_add_le, le_div_iff₀ (by linarith only [hd])]
  have h := sq_nonneg (d - 1 / 6)
  linarith only [h, mul_nonneg (sub_nonneg.mpr hd') h]

/-- Rounding the slope down for positive displacement and up for negative displacement. -/
theorem self_g_nineteen_tangent_rounded {d : ℝ} (hd : 0 ≤ d) (hd' : d ≤ 0.226) :
    0.0129 + (if 1 / 6 ≤ d then 0.13630 else 0.13632) * (d - 1 / 6) +
        0.18 * (d - 1 / 6) ^ 2 ≤
      (0.308 * (21 * d / (9 + 23 * d)) - 0.0066) * d := by
  split_ifs with h <;> linarith only [self_g_nineteen_tangent hd hd', h]

end HarmonicMap
