module

public import HarmonicMap.Defs.SelfChain

/-!
# Squared coefficients for the seventh-column estimate

III.4C.1, (XY2) of `main.tex`. Index each cost by the input
degree. The degree-one lowering term goes to the constant output,
where it needs no cross-term estimate.
-/

@[expose] public section

namespace HarmonicMap

/-- Squared norm bound for the scalar output before multiplication by a coordinate. -/
noncomputable def selfXYFactor (n : ℕ) : ℝ :=
  1 + 12 / (((n : ℝ) + 1) * (n + 3))

/-- Cost of raising degree n, with the weights t₀ = 4/5 and t₂ = 3/5. -/
noncomputable def selfXYUp (n : ℕ) : ℝ :=
  (if n = 0 then 1.8 else if n = 2 then 1.6 else 2) * selfChainWeight n 0 ^ 2

/-- Cost of lowering degree n, with the reciprocal weights. -/
noncomputable def selfXYDown (n : ℕ) : ℝ :=
  if n = 0 then 0 else
    (if n = 1 then 1 else if n = 2 then 2.25 else if n = 4 then 8 / 3 else 2) *
      selfChainWeight (n - 1) 0 ^ 2

/-- Angular energy per squared norm of the raising contraction of vector degree i + 1. -/
noncomputable def selfXYRaise (i : ℕ) : ℝ :=
  ((i : ℝ) + 1) * (i + 5) * (2 * i + 8) / (i + 2)

/-- Angular energy per squared norm of the lowering contraction of vector degree i + 1. -/
noncomputable def selfXYLower (i : ℕ) : ℝ :=
  ((i : ℝ) + 1) * (i + 5) * (2 * i + 4) / (i + 4)

end HarmonicMap
