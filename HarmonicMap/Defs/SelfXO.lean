module

public import Mathlib.Basic.Real.Basic

/-!
# The odd radial cost

III.4D.4, (4D.3) of `main.tex`. The piecewise affine function
interpolates the four given values and is constant after 0.40.
-/

@[expose] public section

namespace HarmonicMap

/-- Upper profile for the odd angular average, with a separate small-g loss. -/
noncomputable def selfXOQ (g : ℝ) : ℝ :=
  if g < 0.08 then 23.375 * g
  else if g < 0.125 then 1.87 + 56 / 9 * (g - 0.08)
  else if g < 0.40 then 2.15 + 18 / 11 * (g - 0.125)
  else 2.60

end HarmonicMap
