module

public import Mathlib.Basic.Real.Basic
public import Mathlib.Tactic.NormNum.OfScientific

/-!
# Potentials at angular degree two

III.5D.1 and III.5D.3 of `main.tex`. The variable r is the radius
and the parameter p represents the size of the spread.
-/

@[expose] public section

namespace HarmonicMap

/-- The even lowering potential in (HB). -/
noncomputable def selfHBY (p r : ℝ) : ℝ :=
  15.09 + 54.22 * r ^ 2 - (29.795 + 11.5 * p) * r - 9.887 * r ^ 3

/-- The even complementary potential in (HB). -/
noncomputable def selfHBZ (p r : ℝ) : ℝ :=
  18.65 + 75.31 * r ^ 2 - (34.215 + 11.5 * p) * r - 9.887 * r ^ 3

/-- The lowering potential after paying for the two odd interactions in (OC2). -/
noncomputable def selfOCY (r : ℝ) : ℝ :=
  38 + 78.29 * r ^ 2 - 41.295 * r - 9.887 * r ^ 3

/-- The complementary potential after paying for the two odd interactions in (OC2). -/
noncomputable def selfOCZ (r : ℝ) : ℝ :=
  32 + 94.10 * r ^ 2 - 45.715 * r - 9.887 * r ^ 3

end HarmonicMap
