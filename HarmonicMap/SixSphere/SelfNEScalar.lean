module

public import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Tactic.Linarith

/-!
# Trace rounding in the fixed mean

III.7B.3 of `main.tex`. Retain the signed scalar product in the
mixed term and absorb its small rounding error in the pure terms.
-/

public section

namespace HarmonicMap

/-- The scalar terms before the inverse in III.7B.3. -/
theorem self_ne_scalar (X V Y h : ℝ) (hh : 0 ≤ h) (hy : |Y| ≤ X * V) :
    1.666 * X ^ 2 + 2.8 * V ^ 2 - (1.12 + 132.45 * h) * Y ≤
      h * ((-61070931811 / 7207200000 + 8848143 / 2621440 * Real.pi) * X ^ 2 +
        (-189302759 / 6864000 - 35000127 / 1048576 * Real.pi) * Y +
        (-6387791 / 252000 + 5267025 / 65536 * Real.pi) * V ^ 2) +
        (705707 / 423500 * X ^ 2 - 1.12 * Y + 2.8 * V ^ 2) := by
  let A : ℝ := -61070931811 / 7207200000 + 8848143 / 2621440 * Real.pi
  let B : ℝ := -189302759 / 6864000 - 35000127 / 1048576 * Real.pi + 132.45
  let C : ℝ := -6387791 / 252000 + 5267025 / 65536 * Real.pi
  have ha : 2 ≤ A := by unfold A; linarith only [Real.pi_gt_d6]
  have hb : 0 ≤ B := by unfold B; linarith only [Real.pi_lt_d6]
  have hb' : B ≤ 0.01 := by unfold B; linarith only [Real.pi_gt_d6]
  have hc : 227 ≤ C := by unfold C; linarith only [Real.pi_gt_d6]
  have ht : 0 ≤ A * X ^ 2 + B * Y + C * V ^ 2 := by
    have h := mul_le_mul hb' hy (abs_nonneg _) (by norm_num)
    linarith only [h, mul_le_mul_of_nonneg_left (neg_le_abs Y) hb,
      mul_le_mul_of_nonneg_right ha (sq_nonneg X), mul_le_mul_of_nonneg_right hc (sq_nonneg V),
      sq_nonneg (X - V), sq_nonneg X, sq_nonneg V]
  dsimp only [A, B, C] at ht
  linarith only [mul_nonneg hh ht, sq_nonneg X]

end HarmonicMap
