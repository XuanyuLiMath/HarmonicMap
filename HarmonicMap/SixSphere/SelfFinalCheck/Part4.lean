module

public import HarmonicMap.Defs.SelfFinalTable

/-!
# The last finite check, file 4 of 10

III.8.6 of `main.tex`, (8.17) on three rectangles and their four edges. The kernel evaluates the
Bernstein coefficients and the tests in exact rational arithmetic (`decide +kernel`, no
`native_decide`).
-/

public section

namespace HarmonicMap

/-- The test on the rectangle `(1, 3)`. -/
theorem finalRect_1_3 : finalRect 1 3 = true := by
  decide +kernel

/-- The test on the rectangle `(1, 4)`. -/
theorem finalRect_1_4 : finalRect 1 4 = true := by
  decide +kernel

/-- The test on the rectangle `(1, 5)`. -/
theorem finalRect_1_5 : finalRect 1 5 = true := by
  decide +kernel

end HarmonicMap
