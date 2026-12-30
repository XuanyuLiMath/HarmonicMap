module

public import HarmonicMap.Defs.SelfNU
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Quartic comparisons for the matrix remainders

III.7B.8 of `main.tex`, (FI17). The seventh mode and the higher
remainder contribute independently to the squared norm in each row.
-/

public section

namespace HarmonicMap

/-- Both squared prices dominate the sums of the corresponding squared bounds. -/
theorem self_nu_quartic (X V : ℝ) (hx : 0 ≤ X) (hv : 0 ≤ V) :
    (selfNUQuad 6 5.9 1.6 X V) ^ 2 + (selfNUQuad 4.65 4.99 1.34 X V) ^ 2 ≤
      (selfNUQuad 7.7 7.9 2.2 X V) ^ 2 ∧
    (selfNUQuad 0.6 3.7 0.75 X V) ^ 2 + (selfNUQuad 2.35 3.12 0.80 X V) ^ 2 ≤
      (selfNUQuad 2.5 5 1.2 X V) ^ 2 := by
  unfold selfNUQuad
  constructor
  · apply sub_nonneg.mp
    have h : 0 ≤ 1.6675 * X ^ 4 + 4.453 * X ^ 3 * V + 4.9179 * X ^ 2 * V ^ 2 +
        2.5068 * X * V ^ 3 + 0.4844 * V ^ 4 := by positivity
    exact h.trans_eq (by ring)
  · apply sub_nonneg.mp
    have h : 0 ≤ 0.3675 * X ^ 4 + 5.896 * X ^ 3 * V + 2.9156 * X ^ 2 * V ^ 2 +
        1.458 * X * V ^ 3 + 0.2375 * V ^ 4 := by positivity
    exact h.trans_eq (by ring)

end HarmonicMap
