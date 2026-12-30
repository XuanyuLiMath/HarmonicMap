module

public import Mathlib.Basic.Real.Basic
public import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.Fintype.Card
import Mathlib.Tactic.Ring

/-!
# Frobenius norm of the cubic projection matrix

III.3E.6, `main.tex` lines 13469–13484. Expand the diagonal and
rank-one terms in the projection from the strong zonal quadratic.
The two terms involving the inner product of b and q cancel.
-/

open Finset

public section

namespace HarmonicMap

/-- The squared norm of the matrix in the cubic estimate of (M.11), with q = 8t + 9d. -/
theorem self_moment_eleven_matrix (b t q : Fin 6 → ℝ) :
    let c := ∑ i, t i * b i
    let G := fun i j => (if i = j then -10 * c else 0) + 10 * t i * b j + b i * q j
    (∑ i, ∑ j, (G i j) ^ 2) =
      400 * c ^ 2 + 100 * (∑ i, t i ^ 2) * (∑ i, b i ^ 2) +
        (∑ i, b i ^ 2) * (∑ i, q i ^ 2) := by
  intro c G
  have he (i j) : G i j ^ 2 =
      (if i = j then 100 * c ^ 2 - 200 * c * (t i * b j) - 20 * c * (b i * q j) else 0) +
      100 * (t i ^ 2 * b j ^ 2) + b i ^ 2 * q j ^ 2 + 20 * ((t i * b i) * (b j * q j)) := by
    unfold G
    split <;> ring
  simp only [he, sum_add_distrib, sum_ite_eq, mem_univ, ite_true, sum_sub_distrib,
    ← mul_sum, ← sum_mul, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul, Nat.cast_ofNat]
  unfold c
  ring

end HarmonicMap
