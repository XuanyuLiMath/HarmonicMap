module

public import Mathlib.Analysis.Real.Sqrt
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-!
# Spread and multiplier bounds for the higher strong modes

III.5B.1, `main.tex` lines 16690–16706. The quadratic upper bound
for the weak moment attains its maximum at the upper endpoint of
the allowed interval for the squared seventh singular value.
-/

public section

namespace HarmonicMap

/-- The moment bound (5B.1) and its consequence for the coupling on each parity. -/
theorem self_ht_spread (p l R w α : ℝ) (hp : 0 ≤ p) (hp' : p ≤ 1)
    (hl : 0 ≤ l) (hl' : l ≤ 0.10) (hα : α ^ 2 ≤ l) (hw : w ^ 2 ≤ 54 * R)
    (hR : R ≤ 1 - 0.414 * p ^ 2 - 1.63 * l) :
    l * w ^ 2 ≤ 54 * l * R ∧ 54 * l * R ≤ 4.52 - 2.23 * p ^ 2 ∧ |α * w| < 2.13 := by
  have h₁ : l * w ^ 2 ≤ 54 * l * R := by
    linarith only [mul_le_mul_of_nonneg_left hw hl]
  have h₂ : 54 * l * R ≤ 4.52 - 2.23 * p ^ 2 := by
    have ht : 0 ≤ 1 - 0.414 * p ^ 2 - 1.63 * (0.10 + l) := by
      linarith only [pow_le_pow_left₀ hp hp' 2, hl']
    linarith only [mul_le_mul_of_nonneg_left hR hl, mul_nonneg (sub_nonneg.mpr hl') ht,
      sq_nonneg p]
  refine ⟨h₁, h₂, abs_lt_of_sq_lt_sq ?_ (by norm_num)⟩
  rw [mul_pow]
  linarith only [mul_le_mul_of_nonneg_right hα (sq_nonneg w), h₁, h₂, sq_nonneg p]

/-- The diagonal rates after charging the pairs from degrees two and three,
and the uniform rate for all higher degrees. -/
theorem self_ht_rates :
    0.4 * Real.sqrt 12.8 * 7.114 + 2.4 * 50.61 / 100 < 11.5 ∧
    0.5 * Real.sqrt 11 * 7.114 + 20 * 50.61 / 1120 < 12.75 ∧
    Real.sqrt 20 * 7.114 ≤ 31.82 := by
  have h₂ : Real.sqrt 12.8 ≤ 3.58 := (Real.sqrt_le_iff).mpr (by norm_num)
  have h₃ : Real.sqrt 11 ≤ 3.32 := (Real.sqrt_le_iff).mpr (by norm_num)
  have h₄ : Real.sqrt 20 ≤ 4.4722 := (Real.sqrt_le_iff).mpr (by norm_num)
  exact ⟨by linarith only [h₂], by linarith only [h₃], by linarith only [h₄]⟩

end HarmonicMap
