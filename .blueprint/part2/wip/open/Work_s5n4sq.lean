module

public import P2.DefsStressCore

open scoped Real

@[expose] public section

namespace HarmonicMap

private theorem stress_variance_sq {W d Tp s β : ℝ} (hβ : β = 0.28 ∨ β = 0.39)
    (hWnn : 0 ≤ W) (hWle : W ≤ 24.848) (hd0 : 0 ≤ d) (hTp : Tp ≤ 0.007168 * d)
    (hs : 0.9557 ≤ s) :
    (W * √(0.017 * d) + 116.25 * β * √(Tp / (7 * s))) ^ 2 ≤ 22.4 * d := by
  have hβ39 : β ≤ 0.39 := by rcases hβ with rfl | rfl <;> norm_num
  have hβ0 : 0 ≤ β := by rcases hβ with rfl | rfl <;> norm_num
  have hs0 : (0 : ℝ) < 7 * s := by linarith [hs]
  have hb1 : √(0.017 * d) ≤ 0.1304 * √d := by
    rw [Real.sqrt_mul (by norm_num : (0:ℝ) ≤ 0.017)]
    exact mul_le_mul_of_nonneg_right
      (by rw [show (0.1304:ℝ) = √(0.1304 ^ 2) from (Real.sqrt_sq (by norm_num)).symm]
          exact Real.sqrt_le_sqrt (by norm_num)) (Real.sqrt_nonneg d)
  have hdiv : Tp / (7 * s) ≤ 0.03274 ^ 2 * d := by
    rw [div_le_iff₀ hs0]
    nlinarith [hTp, mul_nonneg hd0 (show (0:ℝ) ≤ s - 0.9557 by linarith), hd0]
  have hb2 : √(Tp / (7 * s)) ≤ 0.03274 * √d := by
    calc √(Tp / (7 * s)) ≤ √(0.03274 ^ 2 * d) := Real.sqrt_le_sqrt hdiv
      _ = 0.03274 * √d := by rw [Real.sqrt_mul (by norm_num), Real.sqrt_sq (by norm_num)]
  have e1 : W * √(0.017 * d) ≤ 24.848 * (0.1304 * √d) :=
    le_trans (mul_le_mul_of_nonneg_right hWle (Real.sqrt_nonneg _))
      (mul_le_mul_of_nonneg_left hb1 (by norm_num))
  have e2 : 116.25 * β * √(Tp / (7 * s)) ≤ 116.25 * 0.39 * (0.03274 * √d) := by
    calc 116.25 * β * √(Tp / (7 * s))
        ≤ 116.25 * 0.39 * √(Tp / (7 * s)) :=
          mul_le_mul_of_nonneg_right (by nlinarith [hβ39]) (Real.sqrt_nonneg _)
      _ ≤ 116.25 * 0.39 * (0.03274 * √d) := mul_le_mul_of_nonneg_left hb2 (by norm_num)
  have hinner_nn : 0 ≤ W * √(0.017 * d) + 116.25 * β * √(Tp / (7 * s)) :=
    add_nonneg (mul_nonneg hWnn (Real.sqrt_nonneg _))
      (mul_nonneg (by positivity) (Real.sqrt_nonneg _))
  have hinner_le : W * √(0.017 * d) + 116.25 * β * √(Tp / (7 * s)) ≤ 4.7247 * √d := by
    nlinarith [e1, e2, Real.sqrt_nonneg d]
  have hsq : (W * √(0.017 * d) + 116.25 * β * √(Tp / (7 * s))) ^ 2 ≤ (4.7247 * √d) ^ 2 :=
    pow_le_pow_left₀ hinner_nn hinner_le 2
  have hrhs : (4.7247 * √d) ^ 2 = 4.7247 ^ 2 * d := by rw [mul_pow, Real.sq_sqrt hd0]
  nlinarith [hsq, hrhs, hd0]

end HarmonicMap
