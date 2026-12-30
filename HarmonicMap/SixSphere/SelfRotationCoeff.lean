module

public import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity

/-!
# Adjacent-degree coefficients for rotations

In `main.tex` III.1.18, lines 8697–8752, removing the factor `j - 3`
from the comparison of (NE1) with its upper bound leaves a quartic.
Two squares control its negative quadratic term.
-/

public section

namespace HarmonicMap

/-- The common eigenvalue bound and the separate bounds on even degrees in (NE1). -/
theorem self_rotation_coeff {j : ℝ} (hj : 3 ≤ j) :
    let c := 36 / 65 * (7 / 18) * ((2 * j + 7) * (j + 2) * (j + 1) /
      ((2 * j + 9) * (j - 1) * (j + 10)))
    c ≤ 28 / 195 * (1 + (j * (j + 5) - 24) / 1800) ∧
      (j = 4 ∨ j = 6 → c ≤ 0.138) ∧ (8 ≤ j → c ≤ 0.216) := by
  intro c
  have hj0 : 0 ≤ j := by linarith only [hj]
  have hj1 : 0 < j - 1 := by linarith only [hj]
  have hden : 0 < (2 * j + 9) * (j - 1) * (j + 10) := by positivity
  refine ⟨?_, ?_, ?_⟩
  · have h : 0 ≤ 2 * j ^ 4 + 43 * j ^ 3 - 1523 * j ^ 2 + 8498 * j + 65880 := by
      linarith only [sq_nonneg (j ^ 2 - 180), mul_nonneg hj0 (sq_nonneg (j - 14)),
        sq_nonneg j, hj0]
    unfold c
    rw [← mul_div_assoc, div_le_iff₀ hden]
    linarith only [mul_nonneg (sub_nonneg.mpr hj) h]
  · rintro (rfl | rfl) <;> norm_num [c]
  · intro h
    unfold c
    rw [← mul_div_assoc, div_le_iff₀ hden]
    linarith only [h, sq_nonneg j, mul_nonneg hj0 (sq_nonneg j)]

end HarmonicMap
