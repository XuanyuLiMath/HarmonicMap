module

public import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.Linarith

/-!
# Range of the trace coefficient in (FI28)

III.7C.3 of `main.tex`. The constraint (FR4) eliminates the loss from
`R`. The remaining loss from `L` is largest at the endpoint 1.
-/

public section

namespace HarmonicMap

/-- The trace coefficient is positive and at most 28 on the enlarged domain. -/
theorem self_mn_trace_range {p g R L : ℝ} (hp : 0 ≤ p) (hp' : p ≤ 1)
    (hg : 0 ≤ g) (hg' : g ≤ 5 / 3) (hr : 0 ≤ R) (hl : 0 ≤ L) (hl' : L ≤ 1)
    (hr' : R ≤ 0.954 - 0.228 * p ^ 2 - 0.241 * L) :
    let Z := 13.24 - 3.78 * p ^ 2 + (5.57 + 3.27 * p) * g -
      (10.33 - 0.26 * p) * R - (4.72 - 1.26 * p) * L
    0 < Z ∧ Z ≤ 28 := by
  intro Z
  unfold Z
  constructor
  · have h : 0 ≤ 4.72 - 1.26 * p - 10.33 * 0.241 := by linarith only [hp']
    linarith only [hr', mul_nonneg hp hr, mul_le_mul_of_nonneg_left hl' h,
      mul_nonneg hp hg, hg, mul_le_mul_of_nonneg_left hp' hp, hp']
  · linarith only [sq_nonneg p, mul_le_mul_of_nonneg_right hp' hg, hg',
      mul_le_mul_of_nonneg_right hp' hr, hr, mul_le_mul_of_nonneg_right hp' hl, hl]

end HarmonicMap
