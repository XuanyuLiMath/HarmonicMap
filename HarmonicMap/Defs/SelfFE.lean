module

public import HarmonicMap.Defs.SelfZonal
import Mathlib.Tactic.NormNum.OfScientific

/-!
# The even angular average

III.5C.1–2 of `main.tex`. The lower envelope of the eight successive
lines and the final horizontal line gives the polygon in (FE2).
Use the same zonal coordinates as in (2D.4).
-/

@[expose] public section

namespace HarmonicMap

/-- The interpolated lower bound in (FE2) for d at least 0.01. -/
noncomputable def selfFEValue (d : ℝ) : ℝ :=
  min (65 * (d - 0.01) - 1.54)
    (min (26 * (d - 0.02) - 0.89)
    (min ((114 / 7) * (d - 0.04) - 0.37)
    (min (6.8 * (d - 0.075) + 0.20)
    (min ((10 / 3) * (d - 0.125) + 0.54)
    (min (1.6 * (d - 0.20) + 0.79)
    (min (0.72 * (d - 0.35) + 1.03)
    (min (0.35 * (d - 0.60) + 1.21) 1.35)))))))

/-- Coefficient of the squared radial difference at even degree j starting at four. -/
noncomputable def selfFEWeight (j : ℕ) : ℝ :=
  22.83 + 6.35 * ((j : ℝ) * (j + 3) - 28)

/-- One term of the series in (5C.2) in scalar coordinates. -/
noncomputable def selfFERow (d : ℝ) (f : ℕ → ℝ) (j : ℕ) : ℝ :=
  selfFEWeight j * selfZonalH f j ^ 2 +
    (d * ((j : ℝ) * (j + 5)) - 4.4) * f j ^ 2

end HarmonicMap
