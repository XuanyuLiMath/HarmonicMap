module

public import HarmonicMap.SixSphere.SelfWHOneStart
public import HarmonicMap.SixSphere.SelfWHOneTail
import Mathlib.Tactic.Linarith

/-!
# Odd round pivots for angular degree one

III.4F.1 of `main.tex`, (WH4). Index the odd degrees from three by
consecutive natural numbers. The first index reserves 60 and all
subsequent indices reserve 70.
-/

public section

namespace HarmonicMap

/-- The negative of the upward matrix entry is nonnegative from degree three. -/
theorem self_wh_one_coupling (j : ℕ) (hj : 3 ≤ j) : 0 ≤ selfWHOneCoupling j := by
  have hj' : (3 : ℝ) ≤ j := by exact_mod_cast hj
  refine mul_nonneg (mul_nonneg ?_ (self_wh_one_step j).1) (self_wh_one_step (j + 1)).1
  linarith only [hj', sq_nonneg (j : ℝ)]

/-- Each successive odd pivot is positive and satisfies the elimination inequality. -/
theorem self_wh_one_pivots (i : ℕ) :
    let j := 2 * i + 3
    0 < selfWHOnePivot j ∧ selfWHOneCoupling j ^ 2 ≤
      (selfWHOneDiagonal j - (if i = 0 then 60 else 70) - selfWHOnePivot j) *
        selfWHOnePivot (j + 2) := by
  intro j
  by_cases ht : 13 ≤ j
  · rw [ite_eq_right (show i ≠ 0 by omega)]
    exact self_wh_one_tail j ht
  · have ho : Odd j := ⟨i + 1, by omega⟩
    have he : j = 3 ↔ i = 0 := by omega
    simpa only [he] using self_wh_one_start j (by omega) (by omega) ho

end HarmonicMap
