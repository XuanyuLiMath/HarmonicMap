module

public import Mathlib.Basic.Real.Basic
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic.Linarith

/-!
# Paying adjacent costs from the diagonal

III.3B.2–3, `main.tex` lines 12192–12285. In each partial sum,
retain enough at the last index to allow the next coupling.
-/

open Finset

public section

namespace HarmonicMap

/-- Add the charges across an arbitrary finite tail, keeping the initial
cost and dropping the unused nonnegative final reserve. -/
theorem self_odd_sum (A C R : ℕ → ℝ) (D : ℝ) (hD : D + R 0 ≤ A 0)
    (hR : ∀ j, 0 ≤ R j)
    (hC : ∀ j, 2 * C j + R (j + 1) ≤ R j + A (j + 1)) (n : ℕ) :
    D + 2 * (∑ j ∈ range n, C j) ≤ ∑ j ∈ range (n + 1), A j := by
  suffices h : D + 2 * (∑ j ∈ range n, C j) + R n ≤ ∑ j ∈ range (n + 1), A j by
    exact (le_add_of_nonneg_right (hR n)).trans h
  induction n with
  | zero => simpa using hD
  | succ n ih =>
    rw [sum_range_succ C, sum_range_succ A (n + 1)]
    linarith only [ih, hC n]

/-- Sum the skew estimates on degrees at least seven with a separate
charge on degree five. -/
theorem self_odd_skew_sum {m : ℝ} (hm : 0 ≤ m)
    (E B N C : ℕ → ℝ) (hN : ∀ i, 0 ≤ N i) (hB : ∀ i, 0 ≤ B i)
    (hE : 78 + B 0 ≤ E 0) (he : ∀ i, B i + B (i + 1) ≤ E (i + 1))
    (hc : ∀ i, 2 * C (i + 1) ≤ B i * m * N (i + 1) + B i * m * N (i + 2))
    (h₀ : 2 * C 0 ≤ 32.1 * m * N 0 + 78 * m * N 1) (n : ℕ) :
    2 * (∑ i ∈ range (n + 1), C i) ≤
      32.1 * m * N 0 + m * (∑ i ∈ range (n + 1), E i * N (i + 1)) := by
  let A := fun j => m * (E j * N (j + 1))
  let R := fun j => B j * m * N (j + 1)
  have hD : 78 * m * N 1 + R 0 ≤ A 0 := by
    change 78 * m * N 1 + B 0 * m * N 1 ≤ m * (E 0 * N 1)
    linarith only [mul_le_mul_of_nonneg_right hE (mul_nonneg hm (hN 1))]
  have hR (j) : 0 ≤ R j := mul_nonneg (mul_nonneg (hB _) hm) (hN _)
  have hC (i) : 2 * C (i + 1) + R (i + 1) ≤ R i + A (i + 1) := by
    unfold R A
    linarith only [hc i, mul_le_mul_of_nonneg_right (he i) (mul_nonneg hm (hN (i + 2)))]
  have ht := self_odd_sum A (fun i => C (i + 1)) R _ hD hR hC n
  unfold A at ht
  rw [← mul_sum] at ht
  rw [sum_range_succ' C]
  linarith only [h₀, ht]

end HarmonicMap
