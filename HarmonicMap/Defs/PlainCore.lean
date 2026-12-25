module

public import HarmonicMap.Defs.ComparisonCore

/-!
# The constants of the plain comparison as constants of the core inequality

`main.tex` lines 1404–1595: a plain test has no diagonal correction, so the comparison (E.12) is the
core inequality with the correction constants equal to zero.
-/

@[expose] public section

namespace HarmonicMap

/-- The constants of (E.12) for a plain test, as constants of the core inequality: the reciprocal is
bounded by its tangent at `u₀`, and there is no diagonal correction (`main.tex` lines 1471–1487). -/
noncomputable def Comparison.toCore (K : Comparison) : Core where
  T := K.T
  P :=
    { β := K.P.β
      ρ₀ := (1 - 2 * K.P.u₀ + K.T.δz * K.D.z) / (1 - K.P.u₀) ^ 2
      ρ₁ := K.D.z / (18 * (1 - K.P.u₀) ^ 2)
      σ := K.P.σ
      κ := K.P.κ
      C := K.P.C
      Dm' := K.P.Dm'
      Df := K.P.Df
      η := 0
      cD := 0
      cE := 0
      DF := K.DF
      CZ := 0
      Vc := K.Vc }
  D := K.D

end HarmonicMap
