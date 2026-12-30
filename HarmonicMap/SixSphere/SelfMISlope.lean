module

public import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.Linarith

/-!
# A linear lower bound for the symmetric potential

III.7C.1 of `main.tex`. Factor out 1 − r. The cubic
left in the bracket is positive by two squares.
-/

public section

namespace HarmonicMap

/-- The first line bound used in the proof of (FI6). -/
theorem self_mi_slope {q r : ℝ} (hq : 0 ≤ q) (hr : 0 ≤ r) (hr' : r ≤ 1) :
    15.258 - q + (-5.7 + 0.5 * q) * (1 - r ^ 2) ≤
      17.67 + 37.27 * r ^ 2 + 2.72 * r ^ 2 * (1 - r ^ 2) - (29.795 + q) * r -
        9.887 * r ^ 3 := by
  have h : 0 ≤ 8.092 - 21.703 * r + 12.607 * r ^ 2 + 2.72 * r ^ 3 := by
    linarith only [mul_nonneg hr (sq_nonneg (r - 0.7)),
      sq_nonneg (r - 23.0358 / (2 * 16.415))]
  have hs : 0 ≤ 1 - r ^ 2 := by linarith only [hr', mul_le_mul_of_nonneg_left hr' hr]
  linarith only [mul_nonneg (sub_nonneg.mpr hr') h, hs, mul_nonneg hq (sq_nonneg (1 - r))]

end HarmonicMap
