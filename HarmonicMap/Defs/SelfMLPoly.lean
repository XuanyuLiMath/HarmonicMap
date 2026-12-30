module

public import HarmonicMap.Defs.SelfML
public import HarmonicMap.Defs.SelfMI

/-!
# The polynomial on each trace interval

III.7C.3 of `main.tex`. Only the weak denominator is
cleared here. The parameter ν is left as a scalar in the identity.
-/

@[expose] public section

namespace HarmonicMap

/-- The difference in (FI29) multiplied by the weak denominator. -/
noncomputable def selfMLPoly (g T R ξ ν x : ℝ) : ℝ :=
  let d := 1 - 0.75 * x
  let F := 3.03 * x + 0.40 * x ^ 2 + 1.43 * x ^ 3 + 1.05 * x ^ 4 + 0.78 * x ^ 5
  let A := 1065 - 1560 * (x - 0.62) ^ 2
  selfMLRow g T R ξ ν d (d * F) (3.5 * x - 1.80 * d) (d * selfLYTrace x) (d * A)

end HarmonicMap
