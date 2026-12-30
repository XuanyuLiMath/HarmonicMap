module

public import HarmonicMap.Defs.SelfFinalTable

/-!
# The last finite check, file 3 of 10

III.8.6 of `main.tex`, (8.17) on three rectangles and their four edges. The kernel evaluates the
Bernstein coefficients and the tests in exact rational arithmetic (`decide +kernel`, no
`native_decide`).
-/

public section

namespace HarmonicMap

/-- The test on the rectangle `(1, 0)`. -/
theorem finalRect_1_0 : finalRect 1 0 = true := by
  decide +kernel

/-- The test on the rectangle `(1, 1)`. -/
theorem finalRect_1_1 : finalRect 1 1 = true := by
  decide +kernel

/-- The test on the rectangle `(1, 2)`. -/
theorem finalRect_1_2 : finalRect 1 2 = true := by
  decide +kernel

end HarmonicMap
