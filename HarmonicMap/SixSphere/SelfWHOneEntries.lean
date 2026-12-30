module

public import HarmonicMap.SixSphere.SelfWHOneTail
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Height costs and the angular degree-one matrix

III.4F.1 of `main.tex`, (WH4). The height costs in the two neighbouring
degrees determine the diagonal entry. The upper one also determines
the coupling to the next odd degree.
-/

public section

namespace HarmonicMap

private theorem wh_one_step_difference (j : ℕ) (hj : 3 ≤ j) :
    (2 * (j : ℝ) + 7) * selfWHOneStepSq j -
      (2 * (j : ℝ) + 3) * selfWHOneStepSq (j - 1) = 1 := by
  unfold selfWHOneStepSq
  rw [Nat.cast_sub (by omega), Nat.cast_one,
    show 2 * ((j : ℝ) - 1) + 5 = 2 * j + 3 by ring,
    show 2 * ((j : ℝ) - 1) + 7 = 2 * j + 5 by ring]
  field_simp
  ring

/-- The cost of each even height mode used in the odd comparison is nonnegative. -/
theorem self_wh_one_cost_nonneg (k : ℕ) (hk : 2 ≤ k) :
    0 ≤ 7.0376 * (selfWRLambda k - 6) - 8.25 := by
  have hk' : (2 : ℝ) ≤ k := by exact_mod_cast hk
  unfold selfWRLambda
  linarith only [hk', sq_nonneg (k : ℝ)]

/-- The diagonal and coupling obtained by expanding the squared height coefficients. -/
theorem self_wh_one_entries (j : ℕ) (hj : 3 ≤ j) :
    let C := fun k => 7.0376 * (selfWRLambda k - 6) - 8.25
    (7.0376 + 0.6763) * selfWRLambda j - 58.24 -
        C (j - 1) * selfWHOneStepSq (j - 1) - C (j + 1) * selfWHOneStepSq j =
      selfWHOneDiagonal j ∧
    C (j + 1) * selfWHOneStep j * selfWHOneStep (j + 1) = selfWHOneCoupling j := by
  intro C
  constructor
  · unfold C selfWHOneDiagonal selfWRLambda
    rw [Nat.cast_sub (by omega), Nat.cast_one, Nat.cast_succ]
    linarith only [wh_one_step_difference j hj]
  · unfold C selfWHOneCoupling selfWRLambda
    rw [Nat.cast_succ]
    ring

end HarmonicMap
