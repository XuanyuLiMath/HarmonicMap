module

public import Mathlib.Analysis.Real.Sqrt
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-!
# Square completion in the even part of (RE11)

III.3C.5, `main.tex` lines 12826–12892. Retain the prescribed share
of the angular degree-two mass and complete the square in the
remaining positive coefficient.
-/

public section

namespace HarmonicMap

/-- Both remaining coefficients in (RE11) are strictly positive. -/
theorem self_even_eleven_denominators {m γ : ℝ} (_hm : 0 ≤ m) (hm' : m ≤ 0.243)
    (_hγ : 0 ≤ γ) (hγ' : γ ≤ 12.48) :
    1.53 < 23.4 - 51.1 * m - γ * (1 - m) ∧ 0 < 23.4 - 51.1 * m - 1.644 := by
  have h := mul_le_mul_of_nonneg_right hγ' (show 0 ≤ 1 - m by linarith only [hm'])
  constructor <;> linarith only [hm', h]

/-- Keep the cost τ on the nonzonal mass and absorb its linear coupling. -/
theorem self_even_eleven_square {m ℓ M X L Q τ c : ℝ} (hm : 0 ≤ m) (hX : 0 ≤ X)
    (hQ : 0 ≤ Q) (hτ : 0 < 23.4 - 51.1 * m - τ) :
    let P := Real.sqrt (3 / 16) * X
    let v := m ^ 2
    τ * Q ^ 2 + ((3.38 + 32.5 * v + 6.72 * ℓ) * M ^ 2 + (0.90 + 2.8125 * ℓ) * X ^ 2 -
      23 / 14 * L - v * (2.685 * X + c * M) ^ 2 / (23.4 - 51.1 * m - τ)) ≤
      (3.38 + 32.5 * v + 6.72 * ℓ) * M ^ 2 +
        ((4.8 + 15 * ℓ) * P ^ 2 + (23.4 - 51.1 * m) * Q ^ 2 - 23 / 14 * L -
          m * (12.4 * P + 2 * c * M) * Q) := by
  intro P v
  have hP : P ^ 2 = 3 / 16 * X ^ 2 := by
    unfold P
    rw [mul_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 3 / 16)]
  have hr : 12.4 * Real.sqrt (3 / 16) ≤ 2 * 2.685 := by
    apply le_of_sq_le_sq _ (by norm_num)
    rw [mul_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 3 / 16)]
    norm_num
  have hp : m * (12.4 * P + 2 * c * M) * Q ≤ 2 * m * (2.685 * X + c * M) * Q := by
    unfold P
    linarith only [mul_le_mul_of_nonneg_right hr (mul_nonneg (mul_nonneg hm hX) hQ)]
  have hc : 2 * m * (2.685 * X + c * M) * Q - (23.4 - 51.1 * m - τ) * Q ^ 2 ≤
      v * (2.685 * X + c * M) ^ 2 / (23.4 - 51.1 * m - τ) := by
    rw [le_div_iff₀ hτ]
    unfold v
    linarith only [sq_nonneg ((23.4 - 51.1 * m - τ) * Q - m * (2.685 * X + c * M))]
  rw [hP]
  linarith only [hp, hc]

end HarmonicMap
