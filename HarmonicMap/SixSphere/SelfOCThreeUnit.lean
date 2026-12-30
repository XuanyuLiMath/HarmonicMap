module

public import HarmonicMap.Defs.SelfOCThree
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.Linarith

/-!
# Derivative column in the one-to-two pairing

III.5E.1 of `main.tex`. With the trace ratio retained the three
nonzero squared estimates are affine in the squared radius.
-/

public section

namespace HarmonicMap

/-- The unit derivative column has squared bound 0.885 in every block. -/
theorem self_oc_three_unit (p : ℕ) (hp : p ≤ 3) {r : ℝ} (hr : 0 ≤ r) (hr' : r ≤ 1) :
    selfOCThreeBlock p r 0 0 1 ≤ 0.885 := by
  have h : r ^ 2 ≤ 1 := by nlinarith only [hr, hr']
  interval_cases p <;> norm_num [selfOCThreeBlock] <;> linarith only [h, sq_nonneg r]

end HarmonicMap
