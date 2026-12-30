module

public import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.Linarith

/-!
# Scalar tail in (7B.7)

III.7B.6 of `main.tex`. The degree-seven term and the remaining
orthogonal tail contribute their squared norms separately.
-/

public section

namespace HarmonicMap

/-- Combine the two scalar tail bounds and compare with the weighted mass. -/
theorem self_no_tail {X V H T : ℝ} (hx : 0 ≤ X) (hv : 0 ≤ V)
    (hh : |H| ≤ 2.2 * X ^ 2 + 3.7 * X * V + 1.5 * V ^ 2)
    (ht : T - H ^ 2 ≤ (2.7 * X ^ 2 + 3.2 * X * V + 0.90 * V ^ 2) ^ 2) :
    T ≤ (3.6 * X ^ 2 + 5 * X * V + 1.8 * V ^ 2) ^ 2 ∧
      3.6 * X ^ 2 + 5 * X * V + 1.8 * V ^ 2 ≤ 0.187 * (20 * X ^ 2 + 280 * V ^ 2) := by
  constructor
  · linarith only [ht, sq_le_sq.mpr (hh.trans (le_abs_self _)),
      pow_nonneg hx 4, mul_nonneg (pow_nonneg hx 3) hv, sq_nonneg (X * V),
      mul_nonneg hx (pow_nonneg hv 3), pow_nonneg hv 4]
  · linarith only [sq_nonneg (X - 20 * V), sq_nonneg X, sq_nonneg V]

end HarmonicMap
