module

public import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.Linarith

/-!
# The full strong inequality

III.4G.4 of `main.tex`. Add the retained strong expression to the remaining
terms of the spherical comparison, including both mean forms.
-/

public section

namespace HarmonicMap

/-- Collect all five items of the strong comparison. -/
theorem self_ws_five_terms {X Y Z W E F G P Q R B X' Y' : ℝ}
    (h : X + Y + Z + W + E + F + G + P - Q ≤ 0)
    (hs : X + Y + W + G = X' + Y' + R)
    (hb : B ≤ R) :
    B + (X' + Y' + Z + E + F + P - Q) ≤ 0 := by
  linarith only [h, hs, hb]

end HarmonicMap
