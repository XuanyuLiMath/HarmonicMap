module

public import HarmonicMap.Defs.SelfFinalTable

/-!
# The last finite check, file 6 of 10

III.8.6 of `main.tex`, (8.17) on three rectangles and their four edges. The kernel evaluates the
Bernstein coefficients and the tests in exact rational arithmetic (`decide +kernel`, no
`native_decide`).
-/

public section

namespace HarmonicMap

/-- The test on the rectangle `(2, 3)`. -/
theorem finalRect_2_3 : finalRect 2 3 = true := by
  decide +kernel

/-- The test on the rectangle `(2, 4)`. -/
theorem finalRect_2_4 : finalRect 2 4 = true := by
  decide +kernel

/-- The test on the rectangle `(2, 5)`. -/
theorem finalRect_2_5 : finalRect 2 5 = true := by
  decide +kernel

end HarmonicMap
