module

public import HarmonicMap.Defs.SelfXY
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity

/-!
# The five low degree checks for (XY2)

III.4C.1, `main.tex` lines 14628–14641. Use rational weights
on the two inputs to each nonconstant output degree.
-/

public section

namespace HarmonicMap

private theorem xy_weight (n : ℕ) :
    selfChainWeight n 0 ^ 2 =
      ((n : ℝ) + 1) * (n + 4) / ((2 * n + 4) * (2 * n + 6)) := by
  simp only [selfChainWeight, Nat.cast_zero, add_zero, sub_zero]
  rw [Real.sq_sqrt (by positivity)]

private theorem xy_weight_le (n : ℕ) : selfChainWeight n 0 ^ 2 ≤ 1 / 4 := by
  rw [xy_weight, div_le_iff₀ (by positivity)]
  linarith only

/-- All squared costs are nonnegative. -/
theorem self_xy_two_nonneg (n : ℕ) :
    0 ≤ selfXYUp n ∧ 0 ≤ selfXYDown n ∧ 0 ≤ selfXYFactor n := by
  refine ⟨?_, ?_, ?_⟩
  · unfold selfXYUp
    split_ifs <;> positivity
  · unfold selfXYDown
    split_ifs <;> positivity
  · unfold selfXYFactor
    positivity

/-- Sum of the costs at a single input. The constant mode gives equality. -/
theorem self_xy_two_price (n : ℕ) :
    (selfXYUp n + selfXYDown n) * selfXYFactor n ≤ 1.5 := by
  by_cases hn : 5 ≤ n
  · have hf : selfXYFactor n ≤ 5 / 4 := by
      have hn' : 5 ≤ (n : ℝ) := by exact_mod_cast hn
      unfold selfXYFactor
      rw [← le_sub_iff_add_le', div_le_iff₀ (by positivity)]
      linarith only [sq_nonneg ((n : ℝ) - 5), hn']
    have h : selfXYUp n + selfXYDown n ≤ 1 := by
      simp only [selfXYUp, selfXYDown, show n ≠ 0 by omega, show n ≠ 1 by omega,
        show n ≠ 2 by omega, show n ≠ 4 by omega, ite_false]
      linarith only [xy_weight_le n, xy_weight_le (n - 1)]
    exact (mul_le_mul h hf (self_xy_two_nonneg n).2.2 zero_le_one).trans (by norm_num)
  · have : n = 0 ∨ n = 1 ∨ n = 2 ∨ n = 3 ∨ n = 4 := by omega
    rcases this with rfl | rfl | rfl | rfl | rfl <;>
      norm_num [selfXYUp, selfXYDown, selfXYFactor, xy_weight]

end HarmonicMap
