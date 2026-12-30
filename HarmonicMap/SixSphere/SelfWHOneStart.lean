module

public import HarmonicMap.Defs.SelfWHOne
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity

/-!
# Initial pivots for angular degree one

III.4F.1, (WH4) of `main.tex` lines 15622–15656. Squaring the coupling
removes the two square roots. Each of the five comparisons then uses
the exact rational entries of the tridiagonal form.
-/

public section

namespace HarmonicMap

/-- The five odd pivots below degree thirteen retain 60 at three and 70 thereafter. -/
theorem self_wh_one_start (j : ℕ) (hj : 3 ≤ j) (hu : j < 13) (ho : Odd j) :
    0 < selfWHOnePivot j ∧ selfWHOneCoupling j ^ 2 ≤
      (selfWHOneDiagonal j - (if j = 3 then 60 else 70) - selfWHOnePivot j) *
        selfWHOnePivot (j + 2) := by
  have hs (i : ℕ) : selfWHOneStep i ^ 2 = selfWHOneStepSq i := by
    exact Real.sq_sqrt (by unfold selfWHOneStepSq; positivity)
  have h : j = 3 ∨ j = 5 ∨ j = 7 ∨ j = 9 ∨ j = 11 := by
    obtain ⟨k, hk⟩ := ho
    omega
  simp only [selfWHOneCoupling, mul_pow, hs]
  rcases h with rfl | rfl | rfl | rfl | rfl <;>
    norm_num [selfWHOnePivot, selfWHOneDiagonal, selfWHOneStepSq, selfWRLambda]

end HarmonicMap
