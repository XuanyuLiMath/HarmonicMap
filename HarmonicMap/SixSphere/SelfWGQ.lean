module

public import Mathlib.Analysis.Real.Sqrt
import Mathlib.Tactic.Linarith

/-!
# The remaining first-degree pairing in (FI27)

III.4G.3 of `main.tex`, lines 16203–16213. Weighted Cauchy bounds
the square of the two weak factors. The frame budget then bounds
the product of the strong and weak contributions.
-/

public section

namespace HarmonicMap

/-- The squared pairing norm is bounded by the square of the affine frame budget. -/
theorem self_wg_q (P R L l p j : ℝ) (hP : 0 ≤ P) (hR : 0 ≤ R) (hl : 0 ≤ l)
    (h : l ≤ 0.1 * L) (hj : j ^ 2 ≤ 0.1104 * P)
    (hd : P + R + 0.44 * L ≤ 1 - 0.429 * p ^ 2 + 0.277 * L) :
    (62.5 * j * (Real.sqrt l + 0.369 * Real.sqrt R)) ^ 2 / 4 ≤
      9.82 * (1 - 0.429 * p ^ 2 + 0.277 * L) ^ 2 := by
  let D := 1 - 0.429 * p ^ 2 + 0.277 * L
  let w := Real.sqrt l + 0.369 * Real.sqrt R
  have hw : w ^ 2 ≤ 0.16 * L + 0.364 * R := by
    unfold w
    linarith only [h, hR, Real.sq_sqrt hl, Real.sq_sqrt hR,
      sq_nonneg (Real.sqrt l - 0.615 * Real.sqrt R)]
  have hb : w ^ 2 ≤ 0.364 * (D - P) := by
    unfold D
    linarith only [hw, hl, h, hd]
  change (62.5 * j * w) ^ 2 / 4 ≤ 9.82 * D ^ 2
  linarith only [mul_le_mul_of_nonneg_right hj (sq_nonneg w),
    mul_le_mul_of_nonneg_left hb hP, sq_nonneg (D - 2 * P), sq_nonneg D]

end HarmonicMap
