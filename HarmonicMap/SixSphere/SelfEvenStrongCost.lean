module

public import Mathlib.Analysis.Real.Sqrt
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity

/-!
# Projection cost of the skew square on the strong block

III.3C.4, `main.tex` lines 12707–12763. Squaring the mixed estimate
keeps the constants rational and covers vanishing spread and masses.
-/

public section

namespace HarmonicMap

private theorem strong_cost_mixed {m P Q N X : ℝ} (hm : 0 ≤ m)
    (hP : 0 ≤ P) (hQ : 0 ≤ Q) (hN : 0 ≤ N) (hN' : N ≤ 2 * m ^ 2 / 3 * P ^ 2)
    (hX : |X| ≤ 2 / 11 * Real.sqrt (56 * m ^ 2) * Q * Real.sqrt N) :
    Real.sqrt 147 / 2 * ((-2 / 143) * X) ≤ 0.095 * m ^ 2 * P * Q := by
  rw [Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 56), Real.sqrt_sq hm] at hX
  have hx := pow_le_pow_left₀ (abs_nonneg X) hX 2
  simp only [sq_abs, mul_pow, Real.sq_sqrt hN, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 56)] at hx
  have hn := mul_le_mul_of_nonneg_left hN' (by positivity : 0 ≤ m ^ 2 * Q ^ 2)
  apply le_of_sq_le_sq _ (by positivity)
  simp only [mul_pow, div_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 147)]
  linarith only [hx, hn, sq_nonneg (m ^ 2 * P * Q)]

/-- Combined diagonal and mixed costs of the skew fourth projection. -/
theorem self_even_strong_cost {m P Q N H X : ℝ} (hm : 0 ≤ m) (hP : 0 ≤ P)
    (hQ : 0 ≤ Q) (hN : 0 ≤ N) (_hH : 0 ≤ H) (hN' : N ≤ 2 * m ^ 2 / 3 * P ^ 2)
    (hH' : H ≤ 1.764 * m ^ 2 * Q ^ 2)
    (hX : |X| ≤ 2 / 11 * Real.sqrt (56 * m ^ 2) * Q * Real.sqrt N) :
    (Real.sqrt 147 / 2) ^ 2 * (20 / 1573 * N) + H +
        2 * (Real.sqrt 147 / 2) * ((-2 / 143) * X) ≤
      0.312 * m ^ 2 * P ^ 2 + 1.764 * m ^ 2 * Q ^ 2 + 2 * 0.095 * m ^ 2 * P * Q := by
  rw [div_pow, Real.sq_sqrt (by norm_num)]
  linarith only [hN', hH', sq_nonneg (m * P), strong_cost_mixed hm hP hQ hN hN' hX]

end HarmonicMap
