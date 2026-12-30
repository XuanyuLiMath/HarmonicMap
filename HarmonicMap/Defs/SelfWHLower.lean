module

public import Mathlib.Basic.Real.Basic

/-!
# The derivative square in angular degree one

III.4F.1, (WH4) of `main.tex`. The weight and multiplier use
the height z. The scalar lower estimate uses the squared radius s.
-/

@[expose] public section

namespace HarmonicMap

/-- Lower coefficient of the derivative in the conformal direction. -/
noncomputable def selfWHOneD (z : ℝ) : ℝ :=
  6.3536 + 1.14 * (1 - z ^ 2) + 0.7789 / (1 - z ^ 2)

/-- Multiplier for the square completion on odd radial coefficients. -/
noncomputable def selfWHOneL (z : ℝ) : ℝ :=
  (1 - z ^ 2) / z + z / 2 + 0.35 * (1 - z ^ 2) * z

/-- Lower potential after the square completion. -/
noncomputable def selfWHOnePhi (s : ℝ) : ℝ :=
  2.757 + 38.84 * s - 13.915 * s ^ 2 - 4.15 * s ^ 3 + 0.139 * s ^ 4 + 5.257 / s

end HarmonicMap
