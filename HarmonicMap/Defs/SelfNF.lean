module

public import Mathlib.Basic.Real.Basic
public import Mathlib.Order.Interval.Set.Basic

/-!
# The three signed coordinates of the shift

III.7B.4 of `main.tex`. The same coefficient triple multiplies
the input vector wherever it occurs in the angular pairings.
-/

open Set

@[expose] public section

namespace HarmonicMap

/-- The radial coefficients of one signed input in (FI13). -/
noncomputable def selfNFShift (A P E D x y z : ℝ) : ℝ × ℝ × ℝ :=
  let u := -(x - P / E * y) / (2 * (A - P ^ 2 / E))
  (u, (-y) / (2 * E) - P / E * u, (-z) / (2 * D))

/-- A row of the bounds on the signed multipliers in degree order 0, 2, 4. -/
def selfNFWithin (r : ℝ × ℝ × ℝ) (a b c d e f : ℝ) : Prop :=
  r.1 ∈ Icc a b ∧ r.2.1 ∈ Icc c d ∧ r.2.2 ∈ Icc e f

end HarmonicMap
