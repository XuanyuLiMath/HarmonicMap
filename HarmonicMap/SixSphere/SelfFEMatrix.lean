module

public import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.Ring

/-!
# The last three coefficients in (FE2)

III.5C.2 of `main.tex`. Complete squares in the last two variables
of (5C.2). The remaining coefficient has the sign of the determinant.
-/

public section

namespace HarmonicMap

/-- Two positive trailing minors and a nonnegative determinant suffice for the final form. -/
theorem self_fe_matrix {C D E a b c : ℝ} (he : 0 < E) (hd : 0 < D * E - c ^ 2)
    (hc : 0 ≤ C * D * E + 2 * a * b * c - C * c ^ 2 - D * b ^ 2 - E * a ^ 2)
    (x y z : ℝ) :
    0 ≤ C * x ^ 2 + D * y ^ 2 + E * z ^ 2 + 2 * a * x * y + 2 * b * x * z + 2 * c * y * z := by
  apply nonneg_of_mul_nonneg_right _ (mul_pos he hd)
  have h₁ := mul_nonneg hd.le (sq_nonneg (E * z + b * x + c * y))
  have h₂ := sq_nonneg ((D * E - c ^ 2) * y + (E * a - b * c) * x)
  have h₃ := mul_nonneg (mul_nonneg he.le hc) (sq_nonneg x)
  exact (add_nonneg (add_nonneg h₁ h₂) h₃).trans_eq (by ring)

end HarmonicMap
