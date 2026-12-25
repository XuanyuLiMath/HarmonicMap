module

public import HarmonicMap.Defs.SixSphere

/-!
# The pair weight of the odd exterior reserve

`main.tex` lines 4042–4109. The estimate (E.JW) is a sum over the pairs of axes of the singular
frame. `pairTerm` is one summand, and `pairF` is the value of the antisymmetric test matrix.
-/

@[expose] public section

namespace HarmonicMap

/-- The summand `(i, j)` of (E.JW) after the cubic entries have cancelled. -/
noncomputable def pairTerm (β τ l X Y b f : ℝ) : ℝ :=
  5 * β / 12 * (X - Y) ^ 2 * (τ * f - X * Y * f ^ 2 / 2)
    + β / 12 * (X * Y) * (2 * b * f * (X - Y) * ((1 - l) * X - Y) / (X + 2 * Y)
      - 52.5 * β / 3.96 * Y * b ^ 2 * f ^ 2 * (X - Y) ^ 2 / (X + 2 * Y))

/-- The symmetric test value `f` for a pair of axes. -/
noncomputable def pairF (τ X Y : ℝ) : ℝ := (0.985 * τ / (X * Y) + 0.132 / (X + Y)) / 1.432

end HarmonicMap
