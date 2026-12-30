module

public import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity

/-!
# Young bounds at angular degree two

III.4C.3, `main.tex` lines 14755–14803. Apply the same weighted
estimate for the two parity norms to each mixed term. Separate the
constant and linear terms in the radius before rounding the entries
of the table for (4C.7).
-/

public section

namespace HarmonicMap

private theorem aw_two_cross {a c T : ℝ} (ha : 0 ≤ a) (hc : 0 ≤ c) (h : a * c ≤ T)
    (u w : ℝ) :
    2 * a * c * u * w ≤ T * (0.75 * u ^ 2 + 4 / 3 * w ^ 2) := by
  have hu : 2 * u * w ≤ 0.75 * u ^ 2 + 4 / 3 * w ^ 2 := by
    linarith only [sq_nonneg (3 * u - 4 * w)]
  linarith only [mul_le_mul hu h (mul_nonneg ha hc) (by positivity)]

/-- Both rows of the coefficient table for the terms removed using (AW2). -/
theorem self_aw_two_young {a c d e u w r : ℝ} (ha : 0 ≤ a) (hc : 0 ≤ c)
    (hd : 0 ≤ d) (he : 0 ≤ e) (hr : 0 ≤ r) :
    (a * u + c * w) ^ 2 / 5.2 + r / 20 * (c * u + a * w) ^ 2 +
      3 * r / 44 * ((d * u + e * w) ^ 2 + (e * u + d * w) ^ 2) ≤
    ((0.052 + 0.0635 * r) * c ^ 2 + 0.099 * r * d ^ 2 +
      (0.29255 + 0.026063 * r) * a ^ 2 + 0.15341 * r * e ^ 2) * u ^ 2 +
    ((0.285 + 0.024 * r) * c ^ 2 + 0.123 * r * d ^ 2 +
      (0.17821 + 0.09634 * r) * a ^ 2 + 0.21970 * r * e ^ 2) * w ^ 2 := by
  have hac : a * c ≤ 0.36 * c ^ 2 + 0.695 * a ^ 2 := by
    linarith only [sq_nonneg (18 * c - 25 * a), sq_nonneg a]
  have hde : d * e ≤ 0.3 * d ^ 2 + 5 / 6 * e ^ 2 := by
    linarith only [sq_nonneg (3 * d - 5 * e)]
  have h₁ := aw_two_cross ha hc hac u w
  have h₂ := aw_two_cross hd he hde u w
  have h₀ : (a * u + c * w) ^ 2 ≤ 5.2 *
      ((0.052 * c ^ 2 + 0.29255 * a ^ 2) * u ^ 2 +
      (0.285 * c ^ 2 + 0.17821 * a ^ 2) * w ^ 2) := by
    linarith only [h₁, sq_nonneg (c * u), sq_nonneg (c * w),
      sq_nonneg (a * u), sq_nonneg (a * w)]
  have hs : (c * u + a * w) ^ 2 / 20 +
      3 / 44 * ((d * u + e * w) ^ 2 + (e * u + d * w) ^ 2) ≤
      (0.0635 * c ^ 2 + 0.099 * d ^ 2 + 0.026063 * a ^ 2 + 0.15341 * e ^ 2) * u ^ 2 +
      (0.024 * c ^ 2 + 0.123 * d ^ 2 + 0.09634 * a ^ 2 + 0.21970 * e ^ 2) * w ^ 2 := by
    linarith only [h₁, h₂, sq_nonneg (a * u), sq_nonneg (a * w),
      sq_nonneg (d * u), sq_nonneg (d * w), sq_nonneg (e * u), sq_nonneg (e * w)]
  rw [show (5.2 : ℝ) = 26 / 5 by norm_num, div_div_eq_mul_div]
  linarith only [h₀, mul_le_mul_of_nonneg_left hs hr]

end HarmonicMap
