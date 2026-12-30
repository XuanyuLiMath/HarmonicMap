module

public import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum.OfScientific

/-!
# From the minor bounds to the two weighted squares

III.4F.3, (WH10) of `main.tex` lines 15836–15898. Completing the
square in the first coordinate leaves the determinant times the
square of the second coordinate after multiplication by A.
-/

public section

namespace HarmonicMap

/-- The positive minors give the required comparison in the moment and mean coordinates. -/
theorem self_wh_ten_form (z u v p P q Q b m : ℝ) :
    let A := z * (0.15 / 0.03857) - u * p ^ 2 - v * q ^ 2
    let B := z * (6.5 / 0.03857) - u * P ^ 2 - v * Q ^ 2
    let C := u * p * P + v * q * Q
    0 < A ∧ 0 < A * B - C ^ 2 →
      u * (p * b + P * m) ^ 2 + v * (q * b + Q * m) ^ 2 ≤
        z * ((0.15 * b ^ 2 + 6.5 * m ^ 2) / 0.03857) := by
  intro A B C h
  have hc : 2 * C * b * m ≤ A * b ^ 2 + B * m ^ 2 := by
    apply le_of_mul_le_mul_left _ h.1
    linarith only [sq_nonneg (A * b - C * m), mul_nonneg h.2.le (sq_nonneg m)]
  unfold A B C at hc
  simp only [div_eq_mul_inv] at hc ⊢
  linarith only [hc]

end HarmonicMap
