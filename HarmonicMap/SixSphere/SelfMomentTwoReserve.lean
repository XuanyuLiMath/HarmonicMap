module

public import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.Linarith

/-!
# Reserved positive terms in the even moment estimate

III.3E.2, `main.tex` lines 13189–13208. After reserving the two
positive terms, complete the square in Q at the largest allowed m.
The resulting two-variable form dominates a positive multiple of
the square of X − 1.2 Y.
-/

public section

namespace HarmonicMap

private theorem moment_two_square {m W Q : ℝ} (hm' : m ≤ 0.243)
    (hw : 0 ≤ W) (hq : 0 ≤ Q) :
    m * W * Q ≤ (23.4 - 51.1 * m - 2) * Q ^ 2 + 0.00165 * W ^ 2 := by
  linarith only [mul_le_mul_of_nonneg_right hm' (mul_nonneg hw hq),
    mul_le_mul_of_nonneg_right hm' (sq_nonneg Q), sq_nonneg (0.0033 * W - 0.243 * Q),
    sq_nonneg Q]

/-- The even block in (M.2) retains two units of strong mass and 0.038 of zonal moment. -/
theorem self_moment_two_reserve {m ℓ X Y Q : ℝ} (hm : 0 ≤ m) (hm' : m ≤ 0.243)
    (hl : 0 ≤ ℓ) (hx : 0 ≤ X) (hy : 0 ≤ Y) (hq : 0 ≤ Q) :
    2 * Q ^ 2 + 0.038 * X ^ 2 ≤
      (1.208 - 0.64 * m + 2.45 * ℓ) * X ^ 2 + (3.38 + 32.5 * m ^ 2 + 6.72 * ℓ) * Y ^ 2 -
        23 / 14 * Y * X + (23.4 - 51.1 * m) * Q ^ 2 - 5.9 * m * X * Q - 26.5 * m * Y * Q := by
  have hw : 0 ≤ 5.9 * X + 26.5 * Y := by linarith only [hx, hy]
  have hxy : 0 ≤ 0.95 * X ^ 2 + 2.21 * Y ^ 2 - 2.16 * X * Y := by
    linarith only [sq_nonneg (X - 1.2 * Y), sq_nonneg X, sq_nonneg Y]
  linarith only [moment_two_square hm' hw hq, hxy, mul_nonneg hx hy,
    mul_le_mul_of_nonneg_right hm' (sq_nonneg X), sq_nonneg X, sq_nonneg Y,
    mul_nonneg hl (sq_nonneg X), mul_nonneg hl (sq_nonneg Y),
    mul_nonneg hm (mul_nonneg hm (sq_nonneg Y))]

end HarmonicMap
