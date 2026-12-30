module

public import HarmonicMap.Defs.SelfWHOne
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.SplitIfs

/-!
# Angular degree one in the high odd round degrees

III.4F.1 of `main.tex`, (WH4). The bound on the squared height step
gives a lower bound for the diagonal and an upper bound for the
coupling. These suffice for the pivot estimate from degree 13 onward.
-/

public section

namespace HarmonicMap

/-- The upward coefficient is nonnegative and its square is at most one quarter. -/
theorem self_wh_one_step (j : ℕ) :
    0 ≤ selfWHOneStep j ∧ selfWHOneStep j ^ 2 = selfWHOneStepSq j ∧
      selfWHOneStepSq j ≤ 1 / 4 := by
  unfold selfWHOneStep selfWHOneStepSq
  refine ⟨Real.sqrt_nonneg _, Real.sq_sqrt (by positivity), ?_⟩
  rw [div_le_iff₀ (by positivity)]
  linarith

private theorem wh_one_pivot_high (j : ℕ) (hj : 13 ≤ j) :
    selfWHOnePivot j = 2.4 * selfWRLambda j := by
  unfold selfWHOnePivot
  split_ifs <;> first | rfl | omega

private theorem wh_one_coupling_high (j : ℕ) (hj : (13 : ℝ) ≤ j) :
    selfWHOneCoupling j ^ 2 ≤ 1.7594 ^ 2 * selfWRLambda j * selfWRLambda (j + 2) := by
  let A := (j : ℝ) * (j + 7)
  have ha : 260 ≤ A := by
    unfold A
    linarith only [mul_nonneg (sub_nonneg.mpr hj) (show 0 ≤ (j : ℝ) + 20 by positivity)]
  have hsq (i : ℕ) : selfWHOneStep i ^ 2 ≤ 1 / 4 :=
    (self_wh_one_step i).2.1.trans_le (self_wh_one_step i).2.2
  have hc : (7.0376 * A - 8.25) ^ 2 ≤ (7.0376 * A) ^ 2 := by linarith only [ha]
  have hb : A ^ 2 ≤ selfWRLambda j * selfWRLambda (j + 2) := by
    unfold selfWRLambda
    rw [Nat.cast_add, Nat.cast_ofNat]
    unfold A
    linarith only [Nat.cast_nonneg (α := ℝ) j, sq_nonneg (j : ℝ)]
  rw [selfWHOneCoupling, mul_assoc 7.0376, mul_pow, mul_pow]
  calc
    _ ≤ (7.0376 * A) ^ 2 * (1 / 4) * (1 / 4) :=
      mul_le_mul (mul_le_mul hc (hsq j) (sq_nonneg _) (sq_nonneg _))
        (hsq (j + 1)) (sq_nonneg _) (by positivity)
    _ ≤ _ := by linarith only [hb]

/-- After reserving 70, each step in the tail leaves a pivot of at least 2.4 times
the round eigenvalue. -/
theorem self_wh_one_tail (j : ℕ) (hj : 13 ≤ j) :
    0 < selfWHOnePivot j ∧ selfWHOneCoupling j ^ 2 ≤
      (selfWHOneDiagonal j - 70 - selfWHOnePivot j) * selfWHOnePivot (j + 2) := by
  have hj' : (13 : ℝ) ≤ j := by exact_mod_cast hj
  have hL : 234 ≤ selfWRLambda j := by
    unfold selfWRLambda
    linarith only [mul_nonneg (sub_nonneg.mpr hj') (show 0 ≤ (j : ℝ) + 18 by positivity)]
  have hM : selfWHOneStepSq (j - 1) + selfWHOneStepSq j ≤ 1 / 2 := by
    linarith only [(self_wh_one_step (j - 1)).2.2, (self_wh_one_step j).2.2]
  have hD : 4.1951 * selfWRLambda j - 36.521 ≤ selfWHOneDiagonal j := by
    have h : 0 ≤ 7.0376 * (selfWRLambda j - 7) - 8.25 := by linarith only [hL]
    unfold selfWHOneDiagonal
    linarith only [mul_le_mul_of_nonneg_left hM h]
  rw [wh_one_pivot_high j hj, wh_one_pivot_high (j + 2) (by omega)]
  refine ⟨by linarith only [hL], (wh_one_coupling_high j hj').trans ?_⟩
  rw [← mul_assoc]
  apply mul_le_mul_of_nonneg_right _ (show 0 ≤ selfWRLambda (j + 2) by
    unfold selfWRLambda
    positivity)
  linarith only [hD, hL]

end HarmonicMap
