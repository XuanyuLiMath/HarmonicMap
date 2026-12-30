module

public import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# Cost of the signed diagonal correction

III.1.14, `main.tex` lines 7918–7933. Only the mixed terms need
the uniform upper bounds on the moments and the largest positive entry.
-/

public section

namespace HarmonicMap

/-- Cost beyond the terms divided by the normalized energy. -/
theorem self_centered_cost {q e r N m T : ℝ} (hq : 0 ≤ q) (he : 0 ≤ e)
    (hr : r ≤ 1 / 18 + 5 * q / 9 + 4 * e / 3)
    (hN : 0 ≤ N) (hN' : N ≤ 0.065) (hm : 0 ≤ m) (hm' : m ≤ 0.045)
    (hT : 0 ≤ T) (hT' : T ≤ 0.00475) :
    let δ : ℝ := 4.5 * (391 / 261) - 5
    (0.308 * N + 2.32 * m + 4.489 * T) * r + 0.567 * N + 1.011 * T +
      0.4 * δ * (7 * q + 4 * (1 + 6 * e) / 9 - 32 * q / 9) * T ≤
      0.585 * N + 0.13 * m + 1.58 * T + 0.094 * q + 0.207 * e := by
  dsimp only
  have hA : 0.308 * N + 2.32 * m + 4.489 * T ≤ 0.14575 := by
    linarith only [hN', hm', hT']
  linarith only [mul_le_mul_of_nonneg_left hr
      (by positivity : 0 ≤ 0.308 * N + 2.32 * m + 4.489 * T),
    mul_le_mul_of_nonneg_right hA hq, mul_le_mul_of_nonneg_right hA he,
    mul_le_mul_of_nonneg_left hT' hq, mul_le_mul_of_nonneg_left hT' he,
    hN, hm, hT, hq, he]

end HarmonicMap
