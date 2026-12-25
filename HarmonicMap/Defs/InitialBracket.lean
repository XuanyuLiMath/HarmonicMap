module

public import Mathlib.Basic.Real.Basic
public import Mathlib.Tactic.NormNum

/-!
# The right side of the second comparison of II.1.3

`main.tex` lines 1064–1200. The quantity is a function of real numbers only.
-/

@[expose] public section

namespace HarmonicMap

/-- The right side of the second comparison: `3 α + η t₀ + a n + (5 + j) μ + κ γ` for `n = 22/3 + x`
and a bound `a n` of `∑ w_i G_i`. -/
noncomputable def secondBracket (j x μ a : ℝ) : ℝ :=
  3 * ((5.5 + 0.75 * j) * (1 + μ) + (9 + 3 * j) / 35.75 * (13 / 12 + x))
    + (1 + 2 * j / 7 - 47 / 28 * ((9 + 3 * j) / 35.75)) * (35 / 6 - 7 / 8 * x)
    + a * (22 / 3 + x) + (5 + j) * μ
    + (9 + 3 * j) / 35.75 * (13.5 + j / 4 - (4 + j) * (4 / 3 + x))

end HarmonicMap
