module

public import HarmonicMap.SixSphere.SelfAKDiagonal
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum.OfScientific
import Mathlib.Tactic.Positivity

/-!
# Rates after the radially odd cubic cost

III.5A.2 of `main.tex`. Keep the maximum of the two matrix rates through
the comparison with the final symmetric coefficient.
-/

public section

namespace HarmonicMap

/-- The isolated multiplier pays the two rates needed in (AK1) and (AK2). -/
theorem self_ak_multiplier_rates {K p I X : ℝ} (hk : 0 ≤ K)
    (hk' : K ≤ 7.114 * p) (hx : 0 ≤ X) (hi : I ≤ 1.35 * K ^ 2 * X) :
    I / 155 ≤ 0.441 * p ^ 2 * X ∧ I / 100 ≤ 0.684 * p ^ 2 * X := by
  have h := mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hk hk' 2) hx
  constructor <;> linarith only [hi, h, mul_nonneg (sq_nonneg p) hx]

/-- The symmetric coefficient after paying either part of the matrix. -/
theorem self_ak_rate {K p x : ℝ} (hp : 0 ≤ p) (hp' : p ≤ 1)
    (hk : K ≤ 7.114 * p) (hx : 0 ≤ x) :
    6.94 - 6.70 * p + 0.60 * x ≤
      10.2 - 0.441 * p ^ 2 - 0.868 * (1 - 0.70 * x) -
        max (6.70 * p + 1.944) (1.215 * K) := by
  have h := pow_le_one₀ hp hp' (n := 2)
  rw [le_sub_comm]
  exact max_le (by linarith only [h, hx]) (by linarith only [hp', hk, hx, h])

/-- Combining the scalar, skew and symmetric coefficients in units of the radius. -/
theorem self_ak_rates {K p x t I Q X Y : ℝ} (hp : 0 ≤ p) (hp' : p ≤ 1)
    (hk : 0 ≤ K) (hk' : K ≤ 7.114 * p) (hx : 0 ≤ x)
    (ht : 3 / (16 * 155) * t ^ 2 ≤ 0.868 * (1 - 0.70 * x))
    (hX : 0 ≤ X) (hY : 0 ≤ Y) (h : ℝ)
    (hi : I ≤ 1.35 * K ^ 2 * (X + Y + h ^ 2))
    (hq : -(max (6.70 * p + 1.944) (1.215 * K)) * X - 7.51 * Y -
      8.31 * p ^ 2 * h ^ 2 ≤ Q) :
    (6.94 - 6.70 * p + 0.60 * x) * X + 13 * Y - 8.76 * p ^ 2 * h ^ 2 ≤
      10.2 * X + (10.2 + 10.76) * Y + Q - I / 155 - 3 / (16 * 155) * t ^ 2 * X := by
  have h₁ := mul_le_mul_of_nonneg_right (self_ak_rate hp hp' hk' hx) hX
  have h₂ := (self_ak_multiplier_rates hk hk' (by positivity) hi).1
  have h₃ : 13 ≤ 10.2 + 10.76 - 7.51 - 0.441 * p ^ 2 := by
    linarith only [pow_le_one₀ hp hp' (n := 2)]
  linarith only [h₁, h₂, mul_le_mul_of_nonneg_right h₃ hY, hq, mul_le_mul_of_nonneg_right ht hX,
    mul_nonneg (sq_nonneg p) (sq_nonneg h)]

end HarmonicMap
