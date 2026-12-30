module

public import HarmonicMap.Defs.SelfWR
import HarmonicMap.SixSphere.SelfWRTail
import HarmonicMap.SixSphere.SelfZonalBasic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Lower pivots in the even radial form

III.4A.2, `main.tex` lines 13708–13758. The two projection corrections
enter the first two diagonals and their shared off-diagonal. From degree
twelve the comparison pivot is 2.5 times the round eigenvalue.
-/

public section

namespace HarmonicMap

private theorem even_low_cases {j : ℕ} (hj : 2 ≤ j) (he : Even j) (hl : j ≤ 10) :
    j = 2 ∨ j = 4 ∨ j = 6 ∨ j = 8 ∨ j = 10 := by
  obtain ⟨k, hk⟩ := he
  omega

/-- The five squared off-diagonal bounds in the even table. -/
theorem self_wr_even_low (j : ℕ) (hj : 2 ≤ j) (he : Even j) (hl : j ≤ 10) :
    selfWREvenB j ^ 2 ≤ (if j = 2 then 358 else if j = 4 then 3053 else
      if j = 6 then 11800 else if j = 8 then 30650 else 64600) := by
  rcases even_low_cases hj he hl with rfl | rfl | rfl | rfl | rfl <;>
    norm_num [selfWREvenB, selfWRC, mul_pow, self_zonal_c_sq]

private theorem even_low_pivot (j : ℕ) (hj : 2 ≤ j) (he : Even j) (hl : j ≤ 10) :
    0 < selfWREvenP j ∧
      selfWREvenP j + selfWREvenB j ^ 2 / selfWREvenP (j + 2) +
        (if 4 ≤ j then 18.9 else 0) ≤ selfWREvenD j := by
  have h := self_wr_even_low j hj he hl
  have h₀ : 0 < selfWREvenP j ∧ 0 < selfWREvenP (j + 2) := by
    rcases even_low_cases hj he hl with rfl | rfl | rfl | rfl | rfl <;>
      norm_num [selfWREvenP, selfWRLambda]
  have hb := div_le_div_of_nonneg_right h h₀.2.le
  refine ⟨h₀.1, (add_le_add (add_le_add le_rfl hb) le_rfl).trans ?_⟩
  have hlow : selfZonalLower j = selfZonalC (j - 1) := by
    cases j with
    | zero => omega
    | succ i => rfl
  simp only [selfWREvenD, selfZonalT, selfZonalM, hlow]
  rcases even_low_cases hj he hl with rfl | rfl | rfl | rfl | rfl <;>
    norm_num [selfWREvenP, selfWRLambda, selfWRC, mul_pow, self_zonal_c_sq]

private theorem even_tail_p (j : ℕ) (hj : 12 ≤ j) :
    selfWREvenP j = 2.5 * selfWRLambda j := by
  rw [show j = j - 12 + 12 by omega]
  rfl

private theorem even_tail_cost (j : ℕ) (hj : 12 ≤ j) :
    selfWREvenB j ^ 2 / selfWREvenP (j + 2) ≤ 1.010 * selfWRLambda j := by
  have hb : |selfWREvenB j| ≤ 1.5884 * ((j : ℝ) * (j + 7)) := by
    rw [selfWREvenB, ite_eq_right (show j ≠ 2 by omega), add_zero, mul_assoc]
    exact (self_wr_tail j hj).2.1
  rw [even_tail_p _ (by omega)]
  have hp : 0 < 2.5 * selfWRLambda (j + 2) := by unfold selfWRLambda; positivity
  apply (div_le_iff₀ hp).mpr
  refine (sq_le_sq' (abs_le.mp hb).1 (abs_le.mp hb).2).trans ?_
  unfold selfWRLambda
  push_cast
  have ha : 0 ≤ (j : ℝ) * (j + 7) := by positivity
  linarith only [ha, sq_nonneg ((j : ℝ) * (j + 7))]

/-- Positive comparison pivots reserving a further 18.9 from degree four on. -/
theorem self_wr_even_pivot (j : ℕ) (hj : 2 ≤ j) (he : Even j) :
    0 < selfWREvenP j ∧
      selfWREvenP j + selfWREvenB j ^ 2 / selfWREvenP (j + 2) +
        (if 4 ≤ j then 18.9 else 0) ≤ selfWREvenD j := by
  by_cases hl : j ≤ 10
  · exact even_low_pivot j hj he hl
  obtain ⟨k, hk⟩ := he
  have hj' : 12 ≤ j := by omega
  have hjr : (12 : ℝ) ≤ j := by exact_mod_cast hj'
  have hL : 204 ≤ selfWRLambda j := by
    unfold selfWRLambda
    linarith only [mul_nonneg (sub_nonneg.mpr hjr) (show 0 ≤ (j : ℝ) + 17 by positivity)]
  rw [even_tail_p j hj', ite_eq_left (show 4 ≤ j by omega)]
  refine ⟨by linarith only [hL], ?_⟩
  have hd : 3.9557 * selfWRLambda j - 62.631 ≤ selfWREvenD j := by
    rw [selfWREvenD, ite_eq_left (show 4 ≤ j by omega), ite_eq_right (show j ≠ 2 by omega),
      ite_eq_right (show j ≠ 4 by omega), add_zero, add_zero]
    exact (self_wr_tail j hj').1
  linarith only [hd, hL, even_tail_cost j hj']

end HarmonicMap
