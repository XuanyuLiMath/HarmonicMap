module

public import Mathlib.Basic.Real.Basic
public import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.BigOperators.Group.Finset.Sigma
import Mathlib.Data.Fintype.Card
import Mathlib.Tactic.Ring

/-!
# Squared norm of the middle projection

III.3C.2, `main.tex` lines 12490–12533. In (3C.2), the symmetric
matrix of the quadratic projection has a common trace correction
on its seven diagonal entries.
-/

open Finset

public section

namespace HarmonicMap

/-- Squaring the entries of the quadratic projection and summing the trace correction. -/
theorem self_even_middle_square (c : Fin 7 → ℝ) (T : Fin 7 → Fin 7 → ℝ)
    (hs : ∀ i j, T i j = T j i) :
    let t := ∑ k, c k * T k k
    let A := ∑ i, c i ^ 2 * ∑ j, T i j ^ 2
    let B := ∑ i, ∑ j, c i * c j * T i j ^ 2
    (∑ i, ∑ j, (2 / 11 * ((c i + c j) * T i j - if i = j then 2 / 7 * t else 0)) ^ 2) =
      8 / 121 * (A + B - 2 / 7 * t ^ 2) := by
  intro t A B
  let X := fun i j => c i ^ 2 * T i j ^ 2
  let Y := fun i j => c i * c j * T i j ^ 2
  let Z := fun i => 4 / 49 * t ^ 2 - 8 / 7 * t * (c i * T i i)
  have he (i j) :
      (2 / 11 * ((c i + c j) * T i j - if i = j then 2 / 7 * t else 0)) ^ 2 =
        4 / 121 * (X i j + X j i + 2 * Y i j + if i = j then Z i else 0) := by
    unfold X Y Z
    by_cases h : i = j
    · subst j
      rw [ite_eq_left rfl, ite_eq_left rfl]
      ring
    · rw [ite_eq_right h, ite_eq_right h, hs j i]
      ring
  have hx : (∑ i, ∑ j, X i j) = A := by simp only [X, A, ← mul_sum]
  have hx' : (∑ i, ∑ j, X j i) = A := by rw [sum_comm]; exact hx
  have hz : (∑ i, Z i) = 7 * (4 / 49 * t ^ 2) - 8 / 7 * t * t := by
    simp only [Z, sum_sub_distrib, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul,
      Nat.cast_ofNat, ← mul_sum, t]
  simp only [he, sum_add_distrib, ← mul_sum, sum_ite_eq, mem_univ, ite_true, hx, hx', hz]
  unfold B Y
  ring

end HarmonicMap
