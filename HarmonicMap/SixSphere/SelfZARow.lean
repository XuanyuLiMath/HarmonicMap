module

public import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity

/-!
# The diagonal increment in one direction

III.1.13, `main.tex` lines 7598–7673, (ZA) and (ZB). Keep the factor
of excess energy on both sides. The two choices of coefficients cover
the ordinary current estimate and the vanishing single-axis current.
-/

public section

namespace HarmonicMap

/-- A lower bound for the factor in the projected trace. -/
theorem self_z_factor {s t r : ℝ} (hp : 0 < 13.5 - 4 * t)
    (hr : 1 - s = t * r) (hr' : r ≤ 8 / 27) :
    1 + t * (8 / 27 - r) ≤ 13.5 * s / (13.5 - 4 * t) := by
  rw [le_div_iff₀ hp]
  linarith only [hr, mul_nonneg (sq_nonneg t) (sub_nonneg.mpr hr')]

end HarmonicMap
