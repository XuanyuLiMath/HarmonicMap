module

public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Tactic.NormNum.OfScientific

/-!
# Degree-one costs from strong degrees zero and two

III.4F.3, (WH10) of `main.tex`. Here x is the squared height,
R the weak moment budget, and l the squared axial coefficient.
-/

@[expose] public section

namespace HarmonicMap

/-- The diagonal of the cost matrix, with true for odd parity. -/
noncomputable def selfWHTenD (odd : Bool) (x R l : ℝ) : ℝ :=
  let s := 1 - x
  let a := if odd then 5.65 - 1.7 * x else 5.5 - 2 * x
  let g := if odd then 17.45 + (42.1 + 5.2 * x) * s else 10.2 + (52.6 + 6.5 * x) * s
  min 4.25 (2.70 + 1.6 * x ^ 2) * R + a * R + l * x * g

/-- The nonnegative mixed entry, counted twice in the quadratic form. -/
noncomputable def selfWHTenK (x R l : ℝ) : ℝ :=
  (46 - 16 * x) * Real.sqrt (l * x * R)

end HarmonicMap
