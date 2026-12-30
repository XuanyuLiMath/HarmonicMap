module

public import Mathlib.Basic.Real.Basic
public import Mathlib.Tactic.NormNum.OfScientific

/-!
# The two moment coefficients of the adjacent angular multiplier

III.4E.1, (WJ) and (WJ2) of `main.tex`. All polynomials are
written in the radius r, so squared height is 1 minus r squared.
-/

@[expose] public section

namespace HarmonicMap

/-- The multiplier of the rotation displacement in (2B.2). -/
noncomputable def selfWJD (r : ℝ) : ℝ :=
  70.125 * r - 11.535 * r ^ 2 - 6.375 * r ^ 3 - 18.175 * r ^ 4

/-- Coefficient of the strong quadratic moment in J. -/
noncomputable def selfWJCoeffB (r : ℝ) : ℝ :=
  let x := 1 - r ^ 2
  (-173.9775) + 723.7804 * x - 259.668675 * x ^ 2 - 0.406725 * x ^ 3 - 0.74 * selfWJD r

/-- Coefficient of the shifted strong mean in J. -/
noncomputable def selfWJCoeffV (r : ℝ) : ℝ :=
  let x := 1 - r ^ 2
  43.95 + 65.488 * x - 7.3185 * x ^ 2 + 0.2805 * x ^ 3 + 4.25 * selfWJD r

/-- Dual squared norm for the strong moment sum σ. -/
noncomputable def selfWJA (r : ℝ) : ℝ :=
  selfWJCoeffB r ^ 2 / 12 + selfWJCoeffV r ^ 2 / 160

/-- Dual squared norm for the strong budget P. -/
noncomputable def selfWJB (r : ℝ) : ℝ :=
  0.03857 * ((selfWJCoeffB r + 0.2 * selfWJCoeffV r) ^ 2 / 0.15 +
    selfWJCoeffV r ^ 2 / 6.5)

end HarmonicMap
