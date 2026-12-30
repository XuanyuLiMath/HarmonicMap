module

public import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum.OfScientific

/-!
# Costs of degree two and the higher angular degrees

III.4G.4 of `main.tex`. Subtract the first diagonal and retain the
kinetic energy at degree two. Split the rotation pairing at both heights.
-/

public section

namespace HarmonicMap

/-- Scalar identity behind the decomposition of (4C.2) used in Section 4E.1. -/
theorem self_wz_split {D₁ D₂ E R L V A W k M M' X Y Z X' Y' Z' P Q : ℝ}
    (hd : D₁ + D₂ + E ≤ R - L) (hm : M = X + Y + Z) (hn : M' = X' + Y' + Z')
    (hp : P = (X - X') / 4) (hq : Q = (Y - Y') / 4) :
    (D₁ + (V + 5 * A - W - 2.625 - 2.15) * X + k * P) +
      E - (V + 5 * A) * X + D₂ ≤
    R - L - (W + 2.625 + 2.15) * M + k * ((M - M') / 4) +
      ((W + 2.625 + 2.15) * Y - k * Q) + ((W + 2.625 + 2.15) * Z - k * ((Z - Z') / 4)) := by
  rw [hm, hn, hp, hq]
  linarith only [hd]

end HarmonicMap
