module

public import Mathlib.Basic.Real.Basic
public import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# The skew difference matrix on the strong axes

III.3C.4, `main.tex` lines 12717–12763. Center the input before
pairing it with the deviations. The removed mean accounts for
the other term of the skew matrix, including at zero spread.
-/

open Finset

public section

namespace HarmonicMap

/-- The squared operator norm of the strong deviation matrix is at most `42 v`. -/
theorem self_even_strong_spread {δ : Fin 6 → ℝ} {v : ℝ} (_hv : 0 ≤ v)
    (hδ : ∑ i, δ i = 0) (h₂ : ∑ i, δ i ^ 2 = 7 * v) (y : Fin 6 → ℝ) :
    (∑ i, (∑ j, (δ i - δ j) * y j) ^ 2) ≤ 42 * v * ∑ j, y j ^ 2 := by
  let S := ∑ i, y i
  let T := ∑ i, δ i * y i
  have hc : ∑ i, δ i * (y i - S / 6) = T := by
    simp only [mul_sub, sum_sub_distrib, ← sum_mul, hδ, zero_mul, sub_zero, T]
  have hs : ∑ i, (y i - S / 6) ^ 2 = (∑ i, y i ^ 2) - S ^ 2 / 6 := by
    have he (i) : (y i - S / 6) ^ 2 = y i ^ 2 - y i * (S / 3) + S ^ 2 / 36 := by ring
    simp only [he, sum_add_distrib, sum_sub_distrib, ← sum_mul, sum_const, card_univ,
      Fintype.card_fin, nsmul_eq_mul, Nat.cast_ofNat]
    unfold S
    ring
  have hcs := sum_mul_sq_le_sq_mul_sq univ δ (fun i => y i - S / 6)
  rw [hc, h₂, hs] at hcs
  have hr (i) : (∑ j, (δ i - δ j) * y j) ^ 2 =
      δ i ^ 2 * S ^ 2 - δ i * (2 * S * T) + T ^ 2 := by
    simp only [sub_mul, sum_sub_distrib, ← mul_sum]
    unfold S T
    ring
  simp only [hr, sum_add_distrib, sum_sub_distrib, ← sum_mul, hδ, h₂, sum_const,
    card_univ, Fintype.card_fin, nsmul_eq_mul, Nat.cast_ofNat, zero_mul, sub_zero]
  linarith only [hcs]

end HarmonicMap
