module

public import Mathlib.Basic.Real.Basic
public import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# The centered fourth moment in six dimensions

III.2C.2, `main.tex` lines 11318–11331. The gap in the degree-two
multiplier estimate is a sum of squares over distinct pairs of axes.
The calculation includes the zero vector without a normalization.
-/

open Finset

public section

namespace HarmonicMap

/-- Sharp fourth moment bound for the six eigenvalues of a trace-free symmetric matrix. -/
theorem self_multiplier_fourth (x : Fin 6 → ℝ) (hx : ∑ i, x i = 0) :
    (∑ i, x i ^ 4) ≤ 0.7 * (∑ i, x i ^ 2) ^ 2 := by
  let Q := ∑ i, x i ^ 2
  let F := fun i j => (20 * x i * x j + 5 * x i ^ 2 + 5 * x j ^ 2 - Q) ^ 2
  have h : ∑ i, F i i ≤ ∑ i, ∑ j, F i j :=
    sum_le_sum fun i _ => single_le_sum (f := F i) (fun _ _ => sq_nonneg _) (mem_univ i)
  have hdiag (i) : F i i = 900 * x i ^ 4 - 60 * Q * x i ^ 2 + Q ^ 2 := by
    unfold F
    ring
  have hpair (i j) : F i j =
      25 * x i ^ 4 + 25 * x j ^ 4 + 450 * x i ^ 2 * x j ^ 2 +
      200 * x i ^ 3 * x j + 200 * x i * x j ^ 3 -
      10 * Q * x i ^ 2 - 10 * Q * x j ^ 2 - 40 * Q * x i * x j + Q ^ 2 := by
    unfold F
    ring
  simp only [hdiag, hpair, sum_add_distrib, sum_sub_distrib, ← Finset.mul_sum, ← Finset.sum_mul,
    hx, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul, Nat.cast_ofNat,
    mul_zero, zero_mul] at h
  unfold Q at h
  linarith only [h]

end HarmonicMap
