module

public import HarmonicMap.Defs.SelfWRDensity
public import HarmonicMap.Defs.SelfWRWeight

/-!
# Energy of the first angular mode

III.4F.1 of `main.tex`, (WH4). The derivative is taken in the axial
conformal direction. Both scalar inputs occur only through their squares.
-/

@[expose] public section

namespace HarmonicMap

/-- The degree-one integrand before the multiplier cost in III.4E.1. -/
noncomputable def selfWHOneForm (z d y : ℝ) : ℝ :=
  let s := 1 - z ^ 2
  let B := selfWRBc + 1.14 * s
  let A := 5 / 4 * (4 * 1.69 ^ 2 - 2.25 * 0.68 ^ 2 - 1.69 ^ 2 / 11) +
    1.14 * (1 - 7 * z ^ 2)
  (B + selfWRSigma / s) * d ^ 2 + (selfWRPotential z + 5 * (A + selfWRSigma / s)) * y ^ 2

end HarmonicMap
