module

public import HarmonicMap.Defs.SelfNR

/-!
# The absolute products in the matrix remainders

III.7B.8 of `main.tex`. The signed seventh projections
are estimated only after each dot product is evaluated.
-/

@[expose] public section

namespace HarmonicMap

/-- Entry bounds for an ordered row with a single budget on both mixed terms. -/
def selfNSAbs (x : ℝ × ℝ × ℝ × ℝ) (a b c : ℝ) : Prop :=
  |x.1| ≤ a ∧ |x.2.1| + |x.2.2.1| ≤ b ∧ |x.2.2.2| ≤ c

end HarmonicMap
