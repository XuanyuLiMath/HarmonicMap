module

public import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.Linarith

/-!
# Normalized moment bounds in (M.3)

III.3E.2, `main.tex` lines 13207–13223. Completing the square in V
gives a uniform lower bound on the normalized moment contribution.
The remaining budget bounds the spread and the cubic denominator.
-/

public section

namespace HarmonicMap

/-- The two-variable determinant estimate for the normalized even moments. -/
theorem self_moment_three_determinant (X V : ℝ) :
    0.0047 * (12 * X ^ 2 + 168 * V ^ 2) ≤ 0.09375 * X ^ 2 + 6.45 * (V - 0.2 * X) ^ 2 := by
  linarith only [sq_nonneg (5.6604 * V - 1.29 * X), sq_nonneg X]

/-- The normalized moment budget implies the strict spread and denominator bounds. -/
theorem self_moment_three {m p X V Y : ℝ} (hm : 0 ≤ m) (hp : p ^ 2 ≤ 17 * m ^ 2)
    (hEV : 12 * X ^ 2 + 168 * V ^ 2 = 1) (hY : (V - 0.2 * X) ^ 2 ≤ Y ^ 2)
    (h : 0.545 * m ^ 2 + 0.09375 * X ^ 2 + 6.45 * Y ^ 2 < 0.03394) :
    m < 0.232 ∧ p ^ 2 ≤ 17 * m ^ 2 ∧ 10 < 16.70 - 20.1 * m - 37.7 * m ^ 2 := by
  have hd := self_moment_three_determinant X V
  rw [hEV] at hd
  have hm' : m < 0.232 := by
    linarith only [h, hd, hY, sq_nonneg (m - 0.232)]
  refine ⟨hm', hp, ?_⟩
  linarith only [hm', mul_le_mul_of_nonneg_left hm'.le hm]

end HarmonicMap
