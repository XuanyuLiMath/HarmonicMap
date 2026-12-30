module

public import Mathlib.Basic.Real.Basic
public import Mathlib.Tactic.NormNum.OfScientific

/-!
# Cost of the two adjacent interactions at degree two

III.4E.4 of `main.tex`. The arguments hO, hE follow the order
of the columns of (WH12). The subscript is the parity at degree
two, opposite to the parity at degree one charged for the pair.
-/

@[expose] public section

namespace HarmonicMap

/-- Both inequalities in (4E.1), with N the squared norm of J. -/
def selfWDPair (r N σ E O hO hE : ℝ) : Prop :=
  0.05625 * N / (12.35 + 7.5 * σ) + 5 * N / (96 * hE) - (12 / r ^ 2 - 11.26) * σ ≤ E + 2.35 ∧
  0.05625 * N / (12.35 + 29.5 * σ) + 5 * N / (96 * hO) - (8 / r ^ 2 - 2) * σ ≤ O + 2.35

end HarmonicMap
