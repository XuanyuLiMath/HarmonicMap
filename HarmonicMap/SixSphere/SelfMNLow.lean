module

public import HarmonicMap.Defs.SelfMN
import Mathlib.Tactic.Linarith

/-!
# The lower interval in (FR5)

III.7C.4 of `main.tex`. For w = 1 − L the two
constant coefficients have positive minima. The remaining terms
are nonnegative on y ≤ .725.
-/

public section

namespace HarmonicMap

/-- Both endpoint tests in g for y below the join. -/
theorem self_mn_low {y w : ℝ} (hy' : y ≤ 0.725) (hw : 0 ≤ w) :
    0 ≤ selfMNJ y 0 (1 - w) ∧ 0 ≤ selfMNJ y (5 / 3) (1 - w) := by
  have h₁ : 0 ≤ 0.15 - 0.34 * y + 0.30 * y ^ 2 := by
    linarith only [sq_nonneg y, sq_nonneg (y - 0.57)]
  have h₂ : 0 ≤ 0.76 - 2.34 * y + 2.13 * y ^ 2 := by
    linarith only [sq_nonneg y, sq_nonneg (y - 0.55)]
  have h₃ := mul_nonneg (sub_nonneg.mpr hy') hw
  dsimp only [selfMNJ, selfMNF, selfMNR]
  rw [max_eq_right (sub_nonpos.mpr hy')]
  constructor
  · linarith only [h₁, h₃, hw, sq_nonneg y, sq_nonneg w]
  · linarith only [h₂, h₃, hw, sq_nonneg y, sq_nonneg w]

end HarmonicMap
