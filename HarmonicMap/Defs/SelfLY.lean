module

public import HarmonicMap.Defs.SelfLW

/-!
# Four potential bounds for the varying quadratic source

III.6B.3 and III.6C.3 of `main.tex`. The variable x is
squared height. Keep the two symmetric charges separate.
-/

@[expose] public section

namespace HarmonicMap

/-- The first potential in (EV7), multiplying the trace square. -/
noncomputable def selfLYTrace (x : ℝ) : ℝ :=
  40 - 855 * x + 3350 * x ^ 2 - 1590 * x ^ 3

/-- The symmetric charge in the lowering column. -/
noncomputable def selfLYLower (x : ℝ) : ℝ :=
  552 - 540 * (x - 0.55) ^ 2

/-- The symmetric charge in the other two columns. -/
noncomputable def selfLYUpper (x : ℝ) : ℝ :=
  481 - 1560 * x + 3095 * x ^ 2 - 1080 * x ^ 3

/-- The common charge for the two skew entries. -/
noncomputable def selfLYSkew (x : ℝ) : ℝ :=
  680 - 2420 * x + 5390 * x ^ 2 - 1870 * x ^ 3

end HarmonicMap
