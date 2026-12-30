module

public import HarmonicMap.Defs.SelfFinalTable

/-!
# The last finite check, file 2 of 10

III.8.6 of `main.tex`, (8.17) on three rectangles and their four edges. The kernel evaluates the
Bernstein coefficients and the tests in exact rational arithmetic (`decide +kernel`, no
`native_decide`).
-/

public section

namespace HarmonicMap

/-- The test on the rectangle `(0, 3)`. -/
theorem finalRect_0_3 : finalRect 0 3 = true := by
  decide +kernel

/-- The test on the rectangle `(0, 4)`. -/
theorem finalRect_0_4 : finalRect 0 4 = true := by
  decide +kernel

/-- The test on the rectangle `(0, 5)`. -/
theorem finalRect_0_5 : finalRect 0 5 = true := by
  decide +kernel

end HarmonicMap
