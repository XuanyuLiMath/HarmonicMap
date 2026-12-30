module

public import HarmonicMap.Defs.SelfWG
public import HarmonicMap.Defs.SelfWHTen
public import HarmonicMap.Defs.SelfWHLower
public import HarmonicMap.Defs.SelfWDFees

/-!
# The two first-mode comparisons

III.4G.2 of `main.tex`. Use the actual charge on the odd mean, with
zero charge at σ = 0. The two splitting multipliers may depend
on the squared height.
-/

@[expose] public section

namespace HarmonicMap

/-- (WH13) with the linear part of the charges moved to the right.
Here j is the scaled squared strong displacement and J is the norm of the interaction. -/
def selfWGThirteen (x r R l p P s j J : ℝ) : Prop :=
  let W := 15.375 - 10 / (1 + 5.5 * P) + 10 * s
  ∃ τ υ : ℝ, 0 < τ ∧ 0 < υ ∧ 1 ≤ τ * υ ∧
    8.62 * r * p + selfWHTenD false x R l + τ * selfWHTenK x R l +
        selfWGFirst x R l s j τ + J ^ 2 / (24 * W) ≤
      22.875 + (selfWHOnePhi (1 - x) - 28.65) + 3.65 * s - selfWDHO x s ∧
    8.62 * r * p + selfWHTenD true x R l + υ * selfWHTenK x R l +
        selfWGFirst x R l s j υ + J ^ 2 / (864 * s) ≤
      40.225 + 6 * s - selfWDHE x

end HarmonicMap
