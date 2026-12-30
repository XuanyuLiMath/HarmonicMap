module

public import HarmonicMap.Defs.SelfEvenComm
import Mathlib.Tactic.Ring

/-!
# Removing the diagonal in the strong commutator

III.3C.4, `main.tex` lines 12769–12798. In each pair only the two
contracted indices of that pair can contribute a diagonal entry.
Interchanging the ordered pair makes the two corrections equal in sum.
-/

open Finset

public section

namespace HarmonicMap

private theorem even_comm_split_row (A B : Fin 6 → Fin 6 → ℝ)
    (ha : ∀ i j, A i j = A j i) (hb : ∀ i j, B i j = B j i) (i j : Fin 6) :
    let X := fun i j => if i = j then 0 else A i j
    let Y := fun i j => if i = j then 0 else B i j
    (∑ k, (A i k * B j k - A j k * B i k)) =
      (∑ k, (X i k * Y j k - X j k * Y i k)) +
      ((A i i - A j j) * B j i + (B j j - B i i) * A i j) := by
  intro X Y
  by_cases hij : i = j
  · subst j
    simp
  let U := A i i * B j i - A j i * B i i
  let V := A i j * B j j - A j j * B i j
  have he (k) : A i k * B j k - A j k * B i k =
      X i k * Y j k - X j k * Y i k +
        ((if i = k then U else 0) + (if j = k then V else 0)) := by
    by_cases hi : i = k
    · subst k
      simp [X, Y, U, Ne.symm hij]
    by_cases hj : j = k
    · subst k
      simp [X, Y, V, hij]
    simp [X, Y, hi, hj]
  have huv : U + V = (A i i - A j j) * B j i + (B j j - B i i) * A i j := by
    unfold U V
    rw [ha j i, hb i j]
    ring
  simp only [he, sum_add_distrib, sum_ite_eq, mem_univ, ite_true, huv]

/-- The commutator is the off-diagonal part plus twice the mixed term. -/
theorem self_even_comm_split (δ : Fin 6 → ℝ) (F : Fin 7 → Fin 6 → Fin 6 → ℝ)
    (hs : ∀ r i j, F r i j = F r j i) :
    let G := fun r i j => if i = j then 0 else F r i j
    selfEvenComm δ F = selfEvenComm δ G +
      2 * ∑ i : Fin 6, ∑ j : Fin 6, (δ i - δ j) ^ 2 *
        ((F i.castSucc i i - F i.castSucc j j) * F j.castSucc j i) ∧
      selfEvenOffSq G = selfEvenOffSq F := by
  intro G
  constructor
  · let P := fun (V : Fin 7 → Fin 6 → Fin 6 → ℝ) (i j : Fin 6) =>
      (δ i - δ j) ^ 2 * ∑ k, (V i.castSucc i k * V j.castSucc j k -
        V i.castSucc j k * V j.castSucc i k)
    let H := fun i j : Fin 6 => (δ i - δ j) ^ 2 *
      ((F i.castSucc i i - F i.castSucc j j) * F j.castSucc j i)
    have he (i j) : P F i j = P G i j + (H i j + H j i) := by
      unfold P H G
      rw [even_comm_split_row _ _ (hs i.castSucc) (hs j.castSucc) i j,
        mul_add, mul_add, sub_sq_comm (δ j) (δ i)]
    change (∑ i, ∑ j, P F i j) = (∑ i, ∑ j, P G i j) + 2 * ∑ i, ∑ j, H i j
    simp only [he, sum_add_distrib]
    rw [sum_comm (f := fun i j => H j i), two_mul]
  · unfold selfEvenOffSq
    refine sum_congr rfl fun r _ => sum_congr rfl fun i _ => sum_congr rfl fun j hj => ?_
    unfold G
    rw [ite_eq_right (mem_erase.mp hj).1.symm]

end HarmonicMap
