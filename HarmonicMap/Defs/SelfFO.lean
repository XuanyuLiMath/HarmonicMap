module

public import HarmonicMap.Defs.SelfXO
public import HarmonicMap.Defs.SelfZonal
public import Mathlib.Tactic.NormNum.OfScientific

/-!
# The odd average and its finite quadratic form

III.5D.4 of `main.tex`. The argument x in the coefficients is p².
The last parameter q of the row coefficients denotes Q(g) + H(g).
-/

@[expose] public section

namespace HarmonicMap

/-- The piecewise affine lower bound retained on the odd average in (OC2). -/
noncomputable def selfFOH (g : ℝ) : ℝ :=
  if g < 0.08 then 1.2 + 22.5 * g
  else if g < 0.125 then 3 + 80 / 3 * (g - 0.08)
  else if g < 0.20 then 4.2 + 80 / 3 * (g - 0.125)
  else if g < 0.40 then 6.2 + 20 * (g - 0.20)
  else if g < 0.60 then 10.2 + 19 * (g - 0.40)
  else if g < 1 then 14 + 17 * (g - 0.60)
  else 20.8 + 13.12 * (g - 1)

/-- Round weight w at an odd degree starting at three. -/
noncomputable def selfFOWeight (j : ℕ) : ℝ :=
  if j = 3 then 13.5 else if j = 5 then 51 else 2.33 * (j : ℝ) * (j + 5) - 47.78

/-- Coefficient of the squared zonal difference in (FO3). -/
noncomputable def selfFOA (x : ℝ) (j : ℕ) : ℝ :=
  10.59 - 5.76 * x + 6.35 * ((j : ℝ) * (j + 3) - 18)

/-- Diagonal coefficient after reserving the cubic cost at degree three. -/
noncomputable def selfFOC (x g q : ℝ) (j : ℕ) : ℝ :=
  (g + 0.03 + 0.075 * x) * selfFOWeight j - (2.522 + q) -
    (if j = 3 then 0.84 + 0.38 * g else 0)

/-- The contribution of a single odd degree. -/
noncomputable def selfFORow (x g q : ℝ) (F : ℕ → ℝ) (j : ℕ) : ℝ :=
  selfFOA x j * selfZonalH F j ^ 2 + selfFOC x g q j * F j ^ 2

/-- The five low rows before adding the nonnegative tail. -/
noncomputable def selfFOForm (x g q : ℝ) (F : ℕ → ℝ) : ℝ :=
  selfFORow x g q F 3 + selfFORow x g q F 5 + selfFORow x g q F 7 +
    selfFORow x g q F 9 + selfFORow x g q F 11

end HarmonicMap
