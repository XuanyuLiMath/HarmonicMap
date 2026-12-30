module

public import HarmonicMap.Defs.SelfNB

/-!
# The twelve scalar charges in the fixed inverse

III.7B.3 of `main.tex`. Use the denominators of (7B.3) only
after estimating the signed numerators on the two lowest rows.
-/

@[expose] public section

namespace HarmonicMap

/-- Four positive charges, already including the factor one quarter of (EV10). -/
noncomputable def selfNCColumn (B E D r x y z w : ℝ) : ℝ :=
  x ^ 2 / (4 * B) + y ^ 2 / (4 * E) + z ^ 2 / (4 * D) + w ^ 2 / (4 * r)

/-- The first four rows of (7B.3), before the gain on the constant row. -/
noncomputable def selfNCY (p q X V : ℝ) : ℝ :=
  selfNCColumn (30.3 + 6.7 * q) (81 + 18.6 * q) (63 + 20 * q) 2
    ((2.51 + 7.78 * p) * X + (12.58 + 23.36 * p) * V)
    ((20.6 + 0.21 * p) * X + (0.14 + 0.70 * p) * V)
    ((4.35 + 0.77 * p) * X + (0.024 + 0.36 * p) * V)
    ((0.091 * p + 0.00003) * X + (0.085 * p + 0.00002) * V)

/-- The raising rows, before the angular factor and the gain on the constant row. -/
noncomputable def selfNCA (q X V : ℝ) : ℝ :=
  selfNCColumn (32 + 4 * q) (76 + 14.99 * q) (49 + 15.8 * q) 2
    (214 * X + 221 * V) (176 * X + 18.2 * V) (22 * X + 7.9 * V) (1.88 * X + 1.24 * V)

/-- The tangential rows, before the angular factor. -/
noncomputable def selfNCN (q X V : ℝ) : ℝ :=
  selfNCColumn (48 + 4 * q) (88 + 14.99 * q) (55 + 15.8 * q) 8
    (100 * X + 305 * V) (48.3 * X + 6.5 * V) (19 * X + 6 * V) (4.41 * X + 0.33 * V)

/-- The gain before dividing by the first lowering denominator. -/
noncomputable def selfNCGain (p X V Y : ℝ) : ℝ :=
  2 * (1.5057 + 7.69 * p) * (12.44 + 23.20 * p) * (X * V + Y) -
    4 * 30.3 * 2.81 * p * V ^ 2

end HarmonicMap
