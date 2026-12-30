module

public import Mathlib.Basic.Real.Basic
public import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# The fourth power bound for centered coordinates

III.1.11, `main.tex` lines 7228–7239. The square remaining in the
compression argument is a sum over distinct pairs. We evaluate it
by summing over all pairs and subtracting the diagonal.
-/

open Finset

public section

namespace HarmonicMap

private theorem fourth_squares {n : ℕ} {z : Fin n → ℝ} (hz : ∑ i, z i = 0) (c : ℝ) :
    let N := (n : ℝ)
    let S := ∑ i, z i ^ 2
    N * (N - 2) * (∑ i, z i ^ 4) ≤
      ((N - 2) ^ 2 + 2) * S ^ 2 - 2 * N * c * S + N * (N - 1) * c ^ 2 := by
  intro N S
  let b := N - 2
  let F := fun i j => (z i ^ 2 + z j ^ 2 + b * z i * z j - c) ^ 2
  have h : ∑ i, F i i ≤ ∑ i, ∑ j, F i j :=
    Finset.sum_le_sum fun i _ => single_le_sum (f := F i) (fun _ _ => sq_nonneg _) (mem_univ i)
  have hdiag (i) : F i i = N ^ 2 * z i ^ 4 - 2 * N * c * z i ^ 2 + c ^ 2 := by
    unfold F b
    ring
  have hpair (i j) : F i j = z i ^ 4 + z j ^ 4 + (b ^ 2 + 2) * z i ^ 2 * z j ^ 2
      + 2 * b * z i ^ 3 * z j + 2 * b * z i * z j ^ 3
      - 2 * c * z i ^ 2 - 2 * c * z j ^ 2 - 2 * b * c * z i * z j + c ^ 2 := by
    unfold F
    ring
  simp only [hdiag, hpair, sum_add_distrib, sum_sub_distrib, ← Finset.mul_sum, ← Finset.sum_mul,
    hz, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul, mul_zero, zero_mul] at h
  unfold S N
  unfold b N at h
  linarith only [h]

/-- **(FP)**. A centered vector with squared norm n/(n−1) has fourth power
sum at most that of the vector with one coordinate −1 and all others 1/(n−1). -/
theorem self_fourth_power {n : ℕ} (hn : 3 ≤ n) {z : Fin n → ℝ} (hz : ∑ i, z i = 0)
    (hz2 : ∑ i, z i ^ 2 = (n : ℝ) / ((n : ℝ) - 1)) :
    ∑ i, z i ^ 4 ≤ 1 + 1 / ((n : ℝ) - 1) ^ 3 := by
  have hn' : (3 : ℝ) ≤ n := by exact_mod_cast hn
  have hr : 0 < (n : ℝ) - 1 := by linarith only [hn']
  have hp : 0 < (n : ℝ) * (n - 2 : ℝ) :=
    mul_pos (by linarith only [hn']) (by linarith only [hn'])
  apply le_of_mul_le_mul_left _ hp
  refine (fourth_squares hz ((n : ℝ) / (n - 1 : ℝ) ^ 2)).trans_eq ?_
  rw [hz2]
  field_simp
  ring

end HarmonicMap
