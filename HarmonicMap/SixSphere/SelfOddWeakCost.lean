module

public import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# Cost of the two weak cubic linear terms

III.3B.4, `main.tex` lines 12372–12422, (RE7). Multiplication by
the positive determinant permits completion of the two squares
without dividing by either the weak mass or the spread.
-/

public section

namespace HarmonicMap

private theorem odd_weak_square {A B C p q r : ℝ} (hA : 0 < A)
    (hD : 0 < A * B - C ^ 2)
    (hr : B * p ^ 2 + A * q ^ 2 + 2 * C * p * q ≤ (A * B - C ^ 2) * r)
    (a b : ℝ) :
    2 * p * a + 2 * q * b + 2 * C * a * b ≤ A * a ^ 2 + B * b ^ 2 + r := by
  apply le_of_mul_le_mul_left _ (mul_pos hA hD)
  linarith only [mul_le_mul_of_nonneg_left hr hA.le,
    mul_nonneg hD.le (sq_nonneg (A * a - C * b - p)),
    sq_nonneg ((A * B - C ^ 2) * b - (A * q + C * p))]

/-- The cost in (RE7) for arbitrary signs of the two linear coefficients. -/
theorem self_odd_weak_cost {m l p q a b : ℝ} (hm : 0 ≤ m) (hv : m ^ 2 ≤ 0.059)
    (hl : 0 ≤ l) (hp : p ^ 2 ≤ 0.764 * l) (hq : q ^ 2 ≤ 6.55 * l * m ^ 2) :
    2 * p * a + 2 * q * b + 2 * 3.47 * m * a * b ≤
      8.074 * a ^ 2 + 8.633 * b ^ 2 + l * (0.0957 + m ^ 2) := by
  have hD : 0 < 8.074 * 8.633 - (3.47 * m) ^ 2 := by linarith only [hv]
  have hpq : p * q ≤ 2.238 * l * m := by
    apply le_of_sq_le_sq _ (by positivity)
    rw [mul_pow]
    refine (mul_le_mul hp hq (sq_nonneg _) (by positivity)).trans ?_
    linarith only [sq_nonneg (l * m)]
  have hcost : 8.633 * 0.764 + (8.074 * 6.55 + 2 * 3.47 * 2.238) * m ^ 2 ≤
      (8.074 * 8.633 - (3.47 * m) ^ 2) * (0.0957 + m ^ 2) := by
    linarith only [hv, mul_nonneg (sq_nonneg m) (sub_nonneg.mpr hv)]
  rw [mul_assoc 2 3.47 m]
  refine odd_weak_square (by norm_num) hD ?_ a b
  linarith only [hp, hq, mul_le_mul_of_nonneg_left hpq hm,
    mul_le_mul_of_nonneg_left hcost hl]

end HarmonicMap
