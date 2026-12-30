module

public import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# A rational test for the degree-two interaction costs

III.4E.4, `main.tex` lines 15522–15540. Clearing the positive denominator
leaves a quadratic in the nonnegative parameter. The two tests bound its
linear term by zero or by the sum of the constant and quadratic terms.
-/

public section

namespace HarmonicMap

/-- An upper bound for the supremum that can be checked without square roots. -/
theorem self_wd_sup {a b c e u m : ℝ} (hb : 0 < b) (hc : 0 < c) (he : 0 ≤ e)
    (hu : 0 ≤ u) (hm : 0 ≤ m)
    (ht : a ≤ b * e + c * m ∨ (a - b * e - c * m) ^ 2 ≤ 4 * c * e * b * m) :
    a * u / (b + c * u) - e * u ≤ m := by
  rw [sub_le_iff_le_add, div_le_iff₀ (show 0 < b + c * u by positivity)]
  have h : (a - b * e - c * m) * u ≤ c * e * u ^ 2 + b * m := by
    rcases ht with h | h
    · exact (mul_nonpos_of_nonpos_of_nonneg (by linarith only [h]) hu).trans (by positivity)
    · apply le_of_sq_le_sq _ (by positivity)
      linarith only [mul_le_mul_of_nonneg_right h (sq_nonneg u), sq_nonneg (c * e * u ^ 2 - b * m)]
  linarith only [h]

end HarmonicMap
