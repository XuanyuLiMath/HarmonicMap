module

public import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.NormNum.OfScientific
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# The corner comparison in (FI27)

III.4G.3 of `main.tex`, lines 16203–16224. After clearing the
denominator, the difference is its bilinear interpolant plus
two nonnegative multiples of the one-variable interpolation errors.
-/

public section

namespace HarmonicMap

/-- The affine bound for the numerator of (FI27) on the unit square, with y = p². -/
theorem self_wg_corners (y L : ℝ) (hy : 0 ≤ y) (hy' : y ≤ 1) (hl : 0 ≤ L) (hl' : L ≤ 1) :
    (1 - 0.429 * y + 0.277 * L) ^ 2 ≤
      (0.994 - 0.495 * y + 0.501 * L) * (1.007 - 0.35 * y + 0.085 * L) := by
  have h₁ := sub_nonneg.mpr hy'
  have h₂ := sub_nonneg.mpr hl'
  apply sub_nonneg.mp
  have he : (0.994 - 0.495 * y + 0.501 * L) * (1.007 - 0.35 * y + 0.085 * L) -
      (1 - 0.429 * y + 0.277 * L) ^ 2 =
      (958 + 844 * y + 853 * L + 20241 * y * L +
        10791 * y * (1 - y) + 34144 * L * (1 - L)) / 1000000 := by ring
  rw [he]
  positivity

end HarmonicMap
