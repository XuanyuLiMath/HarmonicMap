module

public import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.LinearCombination

/-!
# Collecting the seventh-column coefficients

III.4C.1, `main.tex` lines 14569–14582. Multiply by the radius
before converting the trace, so division by the radius is unnecessary.
-/

public section

namespace HarmonicMap

/-- Scalar expansion of the seventh-column bracket. Here U is the angular
trace of the displacement, V is the projected axial derivative. -/
theorem self_xy_one_algebra (r z J p q U V A : ℝ) (hr : r ^ 2 + z ^ 2 = 1)
    (ha : r * A = U + 5 - z * V) :
    let x := z ^ 2
    let k := 1 + 0.1 * x
    let c := 0.8 + 0.3 * x
    let D := (6.8 + 2.7 * x) * (1 - x)
    let dk := 6 - 2 * 0.1 + 24 * 0.1 * x
    let L := 6.25 * r * k - 9.2 - 5.7 * x - 2.7 * x ^ 2
    6.25 * k * (r * J) -
        r * J * (3 * (k * A + 0.2 * z * (r * V)) - dk * (r * (1 + q))) -
        (k * (p + J) - ((1 + 0.3 * x) * (r * J)) * (r * (1 + q))) =
      L * J - k * p + J * (D * q - 3 * k * U) + 3 * z * c * J * V := by
  dsimp only
  linear_combination (-3 * J * (1 + 0.1 * z ^ 2)) * ha +
    (J * ((6.8 + 2.7 * z ^ 2) * (1 + q) - 0.6 * z * V)) * hr

end HarmonicMap
