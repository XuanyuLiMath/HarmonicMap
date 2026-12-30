module

public import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# The shifted strong mean form

III.7A.2 of `main.tex`. Cauchy's inequality puts all dependence on
the two moments into three scalar coefficients and the latitude term.
-/

public section

namespace HarmonicMap

/-- The strong mean estimate in (FI10), before bounding the three coefficients. -/
theorem self_mv_shift (X M V H Y m D ℓ : ℝ) (hD : 0 < D)
    (hM : M ^ 2 = V ^ 2 - 0.4 * Y + X ^ 2 / 25) (hH : H = Y - 0.2 * X ^ 2) :
    let K := 3.38 + (32.5 - 353.44375 / D) * m ^ 2
    let A := 0.90 + 23 / 70 + 3.38 / 25 + (1.30 - 5.335 ^ 2 / D) * m ^ 2
    A * X ^ 2 + K * V ^ 2 - (23 / 14 + 0.4 * K) * Y +
      ℓ * (2.8125 * X ^ 2 + 6.72 * M ^ 2) ≤
    (3.38 + 32.5 * m ^ 2 + 6.72 * ℓ) * M ^ 2 + (0.90 + 2.8125 * ℓ) * X ^ 2 -
      23 / 14 * H - m ^ 2 * (2.685 * X + 13.25 * M) ^ 2 / D := by
  intro K A
  have hc : (2.685 * X + 13.25 * M) ^ 2 ≤
      5.335 * (2.685 * X ^ 2 + 66.25 * M ^ 2) := by
    linarith only [sq_nonneg (X - 5 * M)]
  have he : A * X ^ 2 + K * V ^ 2 - (23 / 14 + 0.4 * K) * Y =
      (0.90 - 5.335 * 2.685 / D * m ^ 2) * X ^ 2 + K * M ^ 2 - 23 / 14 * H := by
    rw [hM, hH]
    dsimp only [A, K]
    ring
  rw [he]
  dsimp only [K]
  have h := div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hc (sq_nonneg m)) hD.le
  simp only [div_eq_mul_inv] at h ⊢
  linarith only [h]

end HarmonicMap
