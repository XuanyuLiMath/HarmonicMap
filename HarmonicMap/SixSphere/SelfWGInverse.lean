module

public import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-!
# Affine lower bound for the inverse comparison

III.4G.3 of `main.tex`, lines 16203–16224. The tangent of the
quadratic quotient at ratio 0.776 leaves positive coefficients
for the constant term, the squared parameter, L and Z.
-/

public section

namespace HarmonicMap

/-- The affine estimate used in (FI27), with y equal to the squared parameter. -/
theorem self_wg_inverse (y L Z : ℝ) (hy : 0 ≤ y) (hl : 0 ≤ L) (hz : 0 < Z) :
    0.994 - 0.495 * y + 0.501 * L ≤ (1 - 0.429 * y + 0.277 * L) ^ 2 / Z +
      ((3.55 / 0.60) * (Z - 1) + 0.444 + 1.6872 * y + 0.7104 * L) / 9.82 := by
  let D := 1 - 0.429 * y + 0.277 * L
  have h : 1.552 * D - 0.776 ^ 2 * Z ≤ D ^ 2 / Z := by
    apply (le_div_iff₀ hz).mpr
    linarith only [sq_nonneg (D - 0.776 * Z)]
  refine le_trans ?_ (add_le_add_left h _)
  rw [add_comm (1.552 * D - 0.776 ^ 2 * Z), ← sub_le_iff_le_add, le_div_iff₀ (by norm_num),
    show (3.55 : ℝ) / 0.60 = 71 / 12 by norm_num]
  unfold D
  linarith only [hy, hl, hz]

end HarmonicMap
