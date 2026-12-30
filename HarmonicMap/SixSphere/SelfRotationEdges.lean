module

public import Mathlib.Basic.Real.Basic
public import Mathlib.Algebra.Order.Chebyshev
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-!
# The two-edge estimates for the double swap

In `main.tex` III.1.18, lines 8800–8818, remove the two chosen axes
before applying Cauchy–Schwarz to the remaining four. The cost bound
also applies when the normalizing mass vanishes.
-/

open Finset

public section

namespace HarmonicMap

/-- Lower bound on the mean of two distinct axes and upper bound on the two edges
from an arbitrary third index, which may coincide with either endpoint. -/
theorem self_rotation_edges {x : Fin 6 → ℝ} {y v : ℝ} (hs : ∑ i, x i = 6 * y)
    (hv : ∑ i, (x i - y) ^ 2 = 7 * v) (hy : 1.14 ≤ y) (hv' : v ≤ 0.088)
    (i h l : Fin 6) (hne : h ≠ l) :
    0.6868 < (x h + x l) / 2 ∧ (x i - x h) ^ 2 + (x i - x l) ^ 2 ≤ 3 * (7 * v) := by
  let r := fun j => x j - y
  let s := (univ.erase h).erase l
  have hl : l ∈ univ.erase h := mem_erase.mpr ⟨hne.symm, mem_univ _⟩
  have he (f : Fin 6 → ℝ) : (∑ j ∈ s, f j) + f l + f h = ∑ j, f j := by
    unfold s
    rw [sum_erase_add _ f hl, sum_erase_add _ f (mem_univ h)]
  have hr : ∑ j ∈ s, r j = -(r h + r l) := by
    have hzero : ∑ j, r j = 0 := by
      simp only [r, sum_sub_distrib, hs, sum_const, card_univ, Fintype.card_fin,
        nsmul_eq_mul, Nat.cast_ofNat, sub_self]
    linarith only [hzero, he r]
  have hm : (∑ j ∈ s, r j ^ 2) + r l ^ 2 + r h ^ 2 = 7 * v :=
    (he fun j => r j ^ 2).trans hv
  constructor
  · have hc := sq_sum_le_card_mul_sum_sq (s := s) (f := r)
    have hs4 : s.card = 4 := by
      unfold s
      rw [card_erase_of_mem hl, card_erase_of_mem (mem_univ h), card_univ, Fintype.card_fin]
    rw [hr, neg_sq, hs4, Nat.cast_ofNat] at hc
    have hb : -0.9064 < r h + r l := by
      linarith only [hc, hm, hv', sq_nonneg (r h - r l), sq_nonneg (r h + r l + 0.9064)]
    unfold r at hb
    linarith only [hy, hb]
  · rw [show x i - x h = r i - r h by unfold r; linarith,
      show x i - x l = r i - r l by unfold r; linarith]
    have hp : r h ^ 2 + r l ^ 2 ≤ 7 * v := by
      linarith only [hm, sum_nonneg (s := s) (fun j _ => sq_nonneg (r j))]
    by_cases hih : i = h
    · subst i
      linarith only [hp, sq_nonneg (r h + r l), sq_nonneg (r h - r l)]
    by_cases hil : i = l
    · subst i
      linarith only [hp, sq_nonneg (r h + r l), sq_nonneg (r h - r l)]
    have hi : i ∈ s := mem_erase.mpr ⟨hil, mem_erase.mpr ⟨hih, mem_univ _⟩⟩
    have h₃ := single_le_sum (fun j _ => sq_nonneg (r j)) hi
    linarith only [hm, h₃, sq_nonneg (r i + r h + r l), sq_nonneg (r h - r l)]

/-- The two-edge coefficient is bounded by the weight in the trace estimate. -/
theorem self_rotation_edge_cost {p q A v a d : ℝ} (hA : 42 * 0.684 * v ≤ A)
    (hp : p ^ 2 + q ^ 2 ≤ 3 * (7 * v)) (had : 0.6868 ≤ (a + d) / 2) :
    (p ^ 2 + q ^ 2) / A ≤ 1.33 * ((a + d) / 2 - 0.135) := by
  have hv : 0 ≤ v := by linarith only [hp, sq_nonneg p, sq_nonneg q]
  have ha : 0 ≤ A := by linarith only [hv, hA]
  rcases ha.eq_or_lt with h | h
  · rw [← h, div_zero]
    linarith only [had]
  · rw [div_le_iff₀ h]
    linarith only [hp, hA, hv, mul_le_mul_of_nonneg_right had ha]

end HarmonicMap
