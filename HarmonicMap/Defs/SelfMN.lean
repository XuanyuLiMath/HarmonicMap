module

public import Mathlib.Basic.Real.Basic
public import Mathlib.Tactic.NormNum.OfScientific

/-!
# The weak correction in the symmetric estimate

III.7C.4 of `main.tex`. Clear the weak denominator and
remove the nonnegative quadratic term in g. The result is
affine in g on the full interval.
-/

@[expose] public section

namespace HarmonicMap

/-- The bound on the weak charge after paying W for both masses. -/
noncomputable def selfMNF (y g : ℝ) : ℝ :=
  1.83 + 0.38 * y + (0.04 - 0.58 * y) * g - 0.022 * g ^ 2 - 3.10 * max (y - 0.725) 0

/-- The upper bound on R obtained from (FR4). -/
noncomputable def selfMNR (y g L : ℝ) : ℝ :=
  1 - 0.429 * y - 0.114 * g - 1.139 * max (y - 0.725) 0 - 0.163 * L

/-- The cleared difference used in the four endpoint tests of (FR5). -/
noncomputable def selfMNJ (y g L : ℝ) : ℝ :=
  let B := 4.52 - 2.23 * y
  let W := 1.20 - 0.20 * g
  B * (selfMNF y g + W * L) - (21.6 * L - B * W) * selfMNR y g L - 0.0008 * B * g ^ 2

end HarmonicMap
