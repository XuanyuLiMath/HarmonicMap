module

public import HarmonicMap.Defs.SelfLAZero

/-!
# The four fixed coefficients preceding (EC6)

III.6B.1 of `main.tex`. On the high mean the constant and
quadratic modes vanish, so only three terms in each coefficient
are needed for the bound in (EV4).
-/

@[expose] public section

namespace HarmonicMap

/-- The common shape of the fixed coefficients in the squared height x. -/
noncomputable def selfLIWeight (A B C D E t : ℝ) : ℝ :=
  let x := t ^ 2
  A + B * x + C * x ^ 2 + D * x ^ 3 + E * (Real.sqrt (1 - x) * (1 + 0.1 * x))

/-- The trace numerator in the b direction. -/
noncomputable def selfLIHB : ℝ → ℝ :=
  selfLIWeight (-16.9921) 1090.8455 23.780825 (-0.406725) 283.05

/-- The trace numerator in the v direction. -/
noncomputable def selfLIHV : ℝ → ℝ :=
  selfLIWeight 37.6825 828.99925 (-84.56225) 0.2805 (-1625.625)

/-- The symmetric numerator in the b direction. -/
noncomputable def selfLISB : ℝ → ℝ :=
  selfLIWeight (-178.9921) 607.8455 (-300.219175) (-0.406725) 0

/-- The symmetric numerator in the v direction. -/
noncomputable def selfLISV : ℝ → ℝ :=
  selfLIWeight (-106.3175) 156.99925 (-84.56225) 0.2805 0

end HarmonicMap
