module

public import HarmonicMap.Defs.SelfNU
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# The quadratic bound for the fifth symmetric row

III.7D.2 of `main.tex`. Use the same square for
both parts of the mixed term. Only the coefficient of the
smaller input needs the upper bound on p.
-/

open Set

public section

namespace HarmonicMap

local notation "𝓡" => (ℝ × ℝ × ℝ)
local notation "𝓒" => (ℝ × ℝ × ℝ × ℝ)

/-- The elementary two-variable comparison for the product terms of (FI23). -/
theorem self_nz_upper {p X V : ℝ} (hp : 0 ≤ p) (hp' : p ≤ 1) (hx : 0 ≤ X) (hv : 0 ≤ V) :
    0.913 * selfNUQuad 23.8 11.3 2.5 X V +
      0.913 * 0.1203 * p * selfNUQuad 17.4 43.1 24.2 X V ≤
    (1.094 + 0.102 * p) * (20 * X ^ 2 + 280 * V ^ 2) := by
  have h₁ := mul_nonneg hp (mul_nonneg hx hv)
  have h₂ := mul_nonneg hp (sq_nonneg X)
  have h₃ := mul_nonneg hp (sq_nonneg V)
  have h₀ := sq_nonneg (X - 35 * V)
  have h : 0.913 * selfNUQuad 23.8 11.3 2.5 X V +
      0.913 * 0.1203 * p * selfNUQuad 17.4 43.1 24.2 X V ≤
      (21.877 + 1.980 * p) * X ^ 2 + 269 * V ^ 2 := by
    unfold selfNUQuad
    refine le_trans (b := 0.913 * ((23.8 + 2.094 * p) * X ^ 2 +
      (11.3 + 5.186 * p) * X * V + (2.5 + 2.912 * p) * V ^ 2)) ?_ ?_
    · linarith only [h₁, h₂, h₃]
    · linarith only [h₀, mul_nonneg hp h₀, mul_le_mul_of_nonneg_right hp' (sq_nonneg V),
        sq_nonneg X, sq_nonneg V, h₂]
  linarith only [h, sq_nonneg X, sq_nonneg V, mul_nonneg hp (sq_nonneg X),
    mul_nonneg hp (sq_nonneg V)]

end HarmonicMap
