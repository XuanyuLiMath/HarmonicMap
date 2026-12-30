module

public import HarmonicMap.Defs.SelfFinalTable

/-!
# The last finite check, file 5 of 10

III.8.6 of `main.tex`, (8.17) on three rectangles and their four edges. The kernel evaluates the
Bernstein coefficients and the tests in exact rational arithmetic (`decide +kernel`, no
`native_decide`).
-/

public section

namespace HarmonicMap

/-- The test on the rectangle `(2, 0)`. -/
theorem finalRect_2_0 : finalRect 2 0 = true := by
  decide +kernel

/-- The test on the rectangle `(2, 1)`. -/
theorem finalRect_2_1 : finalRect 2 1 = true := by
  decide +kernel

/-- The test on the rectangle `(2, 2)`. -/
theorem finalRect_2_2 : finalRect 2 2 = true := by
  decide +kernel

end HarmonicMap
