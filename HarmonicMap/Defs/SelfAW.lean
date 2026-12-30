module

public import HarmonicMap.Defs.SelfWRSix
public import HarmonicMap.Defs.SelfWRWeight

/-!
# Coefficients of the weak interaction by rotation eigenvalue

III.4C.2, (4C.4) of `main.tex`. The second weak coordinate is
Y = 10 v, as in the radial estimates. The index i is the
rotation eigenvalue and x the squared height.
-/

@[expose] public section

namespace HarmonicMap

/-- The mixed angular coefficient from (AE). -/
noncomputable def selfAWC (i b Y x : ℝ) : ℝ :=
  let N := (5 - 2.25 * 0.68 + 5 * 0.10) / 3 - 0.10 * (1 - x)
  let K := 0.45 * b + 1.5 * (Y / 10)
  selfWRSixA b Y x + 4 * (i - 5) * N * K

/-- The coefficient of αz in the mixed angular term from (W7). -/
noncomputable def selfAWU (i x : ℝ) : ℝ :=
  let W := -2 * 2.25 * 0.68 * 0.10 / (4 + 0.10)
  selfWRU x - (i - 5) * W

end HarmonicMap
