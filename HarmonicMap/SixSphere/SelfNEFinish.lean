module

public import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# The fixed inverse after the reciprocal chords

III.7B.3 of `main.tex`. Keep the refinement separate so it passes
through the subtraction without changing sign.
-/

public section

namespace HarmonicMap

/-- The rounding from (7B.3) to (FI12), (FR26) with arbitrary retained term J. -/
theorem self_ne_finish {p q X V Y h J F D A : ℝ}
    (hp : 0 ≤ p) (hq : 0 ≤ q) (hx : 0 ≤ X) (hv : 0 ≤ V)
    (hf : 1.666 * X ^ 2 + 2.8 * V ^ 2 - (1.12 + 132.45 * h) * Y +
      (-2.615 * p * X ^ 2 + 3.976 * p * Y - 0.012 * p * X * V - 7.46 * p * V ^ 2 + J) ≤ F)
    (hd : D ≤ A - ((0.267 + 1.86 * p + 4.53 * p ^ 2) * (X * V + Y) - 2.81 * p * V ^ 2))
    (ha : A ≤ (1.437 + 0.376 * p + 2.056 * p ^ 2) * X ^ 2 +
      (0.540 + 2.685 * p + 5.723 * p ^ 2) * X * V +
      (1.307 + 4.852 * p + 6.107 * p ^ 2) * V ^ 2 -
      q * (0.288 + 0.073 * p + 0.289 * p ^ 2) * X ^ 2) :
    (0.225 - 2.996 * p - 2.065 * p ^ 2 + q * (0.285 + 0.070 * p + 0.28 * p ^ 2)) * X ^ 2 +
      (-1.12 + 3.976 * p - 132.45 * h) * Y -
      (0.56 + 2.72 * p + 5.75 * p ^ 2) * X * V + (1.48 - 12.4 * p - 6.2 * p ^ 2) * V ^ 2 +
      ((0.267 + 1.86 * p + 4.53 * p ^ 2) * (X * V + Y) - 2.81 * p * V ^ 2) + J ≤
      F - D := by
  have h₁ : 0 ≤ (0.004 + 0.005 * p + 0.009 * p ^ 2 +
      q * (0.003 + 0.003 * p + 0.009 * p ^ 2)) * X ^ 2 := by positivity
  have h₂ : 0 ≤ (0.020 + 0.023 * p + 0.027 * p ^ 2) * X * V := by positivity
  have h₃ : 0 ≤ (0.013 + 0.088 * p + 0.093 * p ^ 2) * V ^ 2 := by positivity
  linarith only [hf, hd, ha, h₁, h₂, h₃]

end HarmonicMap
