module

public import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-!
# The constant mode in the radially even comparison

III.5A.3 of `main.tex`. Bound the integrated coefficient of the mean
matrix, then complete the square against the centered matrix to obtain
the first coefficient in (AK2).
-/

public section

namespace HarmonicMap

/-- The lower bound for the integral of the potential after inserting its three moments. -/
theorem self_ak_average_potential :
    let M := 75 * Real.pi / 256
    (-30.81) < -6 * (2.04 + 0.714 / 7 + 0.051 / 21) - 38.4453875 * M + 0.75 * 23.2815 := by
  intro M
  unfold M
  linarith only [Real.pi_lt_d6]

/-- The coefficient of the squared mean before pairing with the centered matrix. -/
theorem self_ak_average {p : ℝ} (hp : 0 ≤ p) :
    let M := 75 * Real.pi / 256
    10.378 - 4.89 * p - 0.630 * p ^ 2 ≤
      39.42 * M - 30.81 + 0.2365 * 23.28 - 0.594 * 54 * 0.01865 -
        (0.784 * M + 0.002 * 23.2815) * 6.364 * p - 0.684 * M * p ^ 2 := by
  intro M
  have h₀ : 10.378 ≤ 39.42 * M - 30.81 + 0.2365 * 23.28 - 0.594 * 54 * 0.01865 := by
    unfold M
    linarith only [Real.pi_gt_d6]
  have h₁ : (0.784 * M + 0.002 * 23.2815) * 6.364 ≤ 4.89 := by
    unfold M
    linarith only [Real.pi_lt_d6]
  have h₂ : 0.684 * M ≤ 0.630 := by
    unfold M
    linarith only [Real.pi_lt_d6]
  exact sub_le_sub (sub_le_sub h₀ (mul_le_mul_of_nonneg_right h₁ hp))
    (mul_le_mul_of_nonneg_right h₂ (sq_nonneg p))

/-- The mixed coefficient and its squared cost per unit squared mean. -/
theorem self_ak_average_mixed :
    Real.sqrt 5.6 + 2.7 * (0.005 + 0.002 * 6.364 + 0.0025 * 54 * 0.021) < 2.423 ∧
      (2.423 : ℝ) ^ 2 / 6.70 < 0.88 := by
  have h : Real.sqrt 5.6 ≤ 2.367 := Real.sqrt_le_iff.mpr ⟨by norm_num, by norm_num⟩
  exact ⟨by linarith only [h], by norm_num⟩

/-- Absorb the mixed term without dividing by the norm of either matrix. -/
theorem self_ak_average_square (v R : ℝ) :
    2 * 2.423 * v * R ≤ 0.88 * v ^ 2 + 6.70 * R ^ 2 := by
  linarith only [sq_nonneg (6.70 * R - 2.423 * v), sq_nonneg v]

/-- The coefficient retained in (AK2) after the mixed term is absorbed. -/
theorem self_ak_average_final {p : ℝ} (hp : 0 ≤ p) (hp' : p ≤ 1) :
    3.95 + 4.88 * (1 - p) + 0.62 * (1 - p ^ 2) ≤
      10.378 - 4.89 * p - 0.630 * p ^ 2 - 0.88 := by
  have h₂ : p ^ 2 ≤ 1 := pow_le_one₀ hp hp'
  linarith only [hp', h₂]

end HarmonicMap
