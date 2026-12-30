module

public import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity

/-!
# Normalized symmetric parameter

III.7C.4 of `main.tex`. Both choices of the maximum in
(ET) are bounded by the same quadratic in p.
-/

public section

namespace HarmonicMap

/-- The two bounds for b used in (FR1) and (FR6). -/
theorem self_mm_b {p : ℝ} (hp : 0 ≤ p) (hp' : p ≤ 1) :
    let q := max (6.706 * p + 7.494 * p ^ 2) (8.582 * p + 0.684 * p ^ 2)
    let b := q / 14.2
    0 ≤ q ∧ q ≤ 14.2 ∧ 0 ≤ b ∧ b ≤ 0.605 * p + 0.395 * p ^ 2 ∧
      0.605 * p + 0.395 * p ^ 2 ≤ p ∧ q = 14.2 * b := by
  intro q b
  have h : p ^ 2 ≤ p := by linarith only [mul_le_mul_of_nonneg_left hp' hp]
  have he : 0.605 * p + 0.395 * p ^ 2 ≤ p := by linarith only [h]
  have hq : q ≤ 14.2 * (0.605 * p + 0.395 * p ^ 2) := by
    refine max_le ?_ ?_ <;> linarith only [hp, h, sq_nonneg p]
  have h₀ : 0 ≤ q := le_max_of_le_left (by positivity)
  have hb : 14.2 * b = q := by rw [mul_comm]; exact div_mul_cancel₀ _ (by norm_num)
  refine ⟨h₀, ?_, ?_, ?_, he, hb.symm⟩ <;> linarith only [hp', h₀, hb, hq, he]

end HarmonicMap
