module

public import Mathlib.Basic.Real.Basic

/-!
# Fixed radial coefficients of the weak average

III.4A.1 and III.4A.3, `main.tex` lines 13640–13677 and
13818–13837. The weighted derivative uses the squared radius,
while the odd linear term involves a polynomial in the radius.
-/

@[expose] public section

namespace HarmonicMap

/-- Constant part of the radial kinetic coefficient. -/
noncomputable def selfWRBc : ℝ :=
  3 / 4 * (4 * 1.69 ^ 2 - 2.25 * 0.68 ^ 2 - 1.69 ^ 2 / 11) +
    2.25 * 0.68 ^ 2 - 2 * 1.14

/-- Round derivative coefficient. -/
noncomputable def selfWRSigma : ℝ := 3 * (1.69 ^ 2 / 11)

/-- Weak coupling as a function of squared height. -/
noncomputable def selfWRU (x : ℝ) : ℝ :=
  27.25 + 5 * 2.25 * 0.68 * 0.10 / (4 + 0.10) + 1.625 * x

/-- Linear mixed coefficient as a polynomial in the radius. -/
noncomputable def selfWRW (r : ℝ) : ℝ :=
  8 * selfWRBc * r ^ 2 + 10 * 1.14 * (r ^ 2) ^ 2 + 6 * selfWRSigma -
    89.74 + 42.45 * (1 - r ^ 2) - r * selfWRU (1 - r ^ 2)

end HarmonicMap
