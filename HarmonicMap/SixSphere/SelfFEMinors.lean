module

public import HarmonicMap.Defs.SelfFEMinors
import Mathlib.Tactic.NormNum.OfScientific

/-!
# Exact minors for the even average

III.5C.2 of `main.tex`. All nine checks use rational arithmetic after the
change of variables in the two outer coordinates.
-/

public section

namespace HarmonicMap

private theorem fe_minors_1 : selfFEMinors 0.01 (-3.8) (-1.54) := by
  norm_num [selfFEMinors]

private theorem fe_minors_2 : selfFEMinors 0.02 (-1.8) (-0.89) := by
  norm_num [selfFEMinors]

private theorem fe_minors_3 : selfFEMinors 0.04 0 (-0.37) := by
  norm_num [selfFEMinors]

private theorem fe_minors_4 : selfFEMinors 0.075 5.1 0.2 := by
  norm_num [selfFEMinors]

private theorem fe_minors_5 : selfFEMinors 0.125 10 0.54 := by
  norm_num [selfFEMinors]

private theorem fe_minors_6 : selfFEMinors 0.2 15.5 0.79 := by
  norm_num [selfFEMinors]

private theorem fe_minors_7 : selfFEMinors 0.35 23 1.03 := by
  norm_num [selfFEMinors]

private theorem fe_minors_8 : selfFEMinors 0.6 31 1.21 := by
  norm_num [selfFEMinors]

private theorem fe_minors_9 : selfFEMinors 1 38 1.35 := by
  norm_num [selfFEMinors]

/-- Positivity with the margins stated below (5C.2) at the nine knots. -/
theorem self_fe_minors :
    selfFEMinors 0.01 (-3.8) (-1.54) ∧
    selfFEMinors 0.02 (-1.8) (-0.89) ∧
    selfFEMinors 0.04 0 (-0.37) ∧
    selfFEMinors 0.075 5.1 0.2 ∧
    selfFEMinors 0.125 10 0.54 ∧
    selfFEMinors 0.2 15.5 0.79 ∧
    selfFEMinors 0.35 23 1.03 ∧
    selfFEMinors 0.6 31 1.21 ∧
    selfFEMinors 1 38 1.35 :=
  ⟨fe_minors_1, fe_minors_2, fe_minors_3, fe_minors_4, fe_minors_5,
    fe_minors_6, fe_minors_7, fe_minors_8, fe_minors_9⟩

end HarmonicMap
