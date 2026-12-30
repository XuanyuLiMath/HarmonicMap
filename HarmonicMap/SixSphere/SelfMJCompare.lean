module

public import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.Linarith

/-!
# The signs of the remaining terms

III.7C.1 of `main.tex`. Both costs have already been
included in the row estimate. Keep the other terms unchanged.
-/

public section

namespace HarmonicMap

/-- Transfer the two prices back to their positions in the full comparison. -/
theorem self_mj_compare (K g C L A I U E Q G J M F X Z : ℝ)
    (h : K + (g / (4 * C) * L + A) + I - U ≤ E) :
    K + (Q + G + I) + (J + M) - F / 4 - X - Z - U ≤
      ((-g) / (4 * C) * L + Q - X + J - Z) + ((-F) / 4 + G - A) + E + M := by
  rw [neg_div]
  linarith only [h]

end HarmonicMap
