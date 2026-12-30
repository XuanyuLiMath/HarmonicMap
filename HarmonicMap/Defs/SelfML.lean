module

public import Mathlib.Basic.Real.Basic
public import Mathlib.Tactic.NormNum.OfScientific

/-!
# The common Bernstein coefficients in (FI29)

III.7C.3 of `main.tex`. Each coefficient is multiplied by the
same positive scale as its two endpoint tests. The integer rows
include the corresponding binomial coefficient.
-/

@[expose] public section

namespace HarmonicMap

/-- The linear expression in the five common coefficients. -/
noncomputable def selfMLRow (g T R ξ ν D F H P A : ℝ) : ℝ :=
  F + H * R - A * ν - 2 * P * ξ + (5.65 - 0.098 * T + 5.30 * g) * D

/-- The endpoint test on the quadratic in g, scaled by k. -/
def selfMLTest (k U W A T : ℝ) : Prop :=
  let a := 112 * U
  let b := (4 + T) * U + 112 * W - A
  let c := (4 + T) * W
  2.87 * k ≤ a ∧ min 0 b ^ 2 < 4 * a * (c - 0.623 * k)

/-- The tests at 0 and 25.2 for a single Bernstein coefficient. -/
def selfMLCert (k D F H P A : ℝ) : Prop :=
  let U := 5.30 * D - 0.00550 * max P 0
  let W := fun T => F + min H 0 + (5.65 - 0.098 * T) * D - 0.00110 * max P 0
  0 < k ∧ 0 < D ∧ selfMLTest k U (W 0) A 0 ∧ selfMLTest k U (W 25.2) A 25.2

end HarmonicMap
