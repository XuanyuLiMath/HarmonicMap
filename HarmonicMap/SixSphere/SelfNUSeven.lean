module

public import HarmonicMap.Defs.SelfNU
import Mathlib.Tactic.Linarith

/-!
# Seventh-mode bounds for the matrix sources

III.7B.8 of `main.tex`. Apply the angular factors to the separate
quadratic bounds on the symmetric and skew projections at degree seven.
-/

public section

namespace HarmonicMap

/-- The two seventh-mode totals used in (FI17). -/
theorem self_nu_seven (X V : ℝ) (hx : 0 ≤ X) (hv : 0 ≤ V) :
    0.913 * selfNUQuad 5.5 4.65 0.82 X V +
      0.913 * 0.1203 * selfNUQuad 1.96 8.50 5.15 X V +
      0.0248 * selfNUQuad 17.4 6.4 3.8 X V +
      0.0055 * selfNUQuad 49 74 23 X V ≤ selfNUQuad 6 5.9 1.6 X V ∧
    0.708 * selfNUQuad 0 3.1 0 X V +
      0.708 * 0.1203 * selfNUQuad 2.94 13.2 7.6 X V +
      0.013 * selfNUQuad 25 25 5.3 X V ≤ selfNUQuad 0.6 3.7 0.75 X V := by
  unfold selfNUQuad
  constructor <;> linarith only [sq_nonneg X, mul_nonneg hx hv, sq_nonneg V]

end HarmonicMap
