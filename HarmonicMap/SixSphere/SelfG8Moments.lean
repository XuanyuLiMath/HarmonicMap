module

public import Mathlib.Basic.Real.Basic
public import Mathlib.Algebra.Order.Chebyshev
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-!
# Six centered deviations in (G8)

In `main.tex` III.1.15, lines 8120–8141, the positive parts have at
most five nonzero entries and their sum is half the sum of absolute
deviations. Cauchy–Schwarz on the five other entries also bounds each
individual squared deviation.
-/

open Finset

public section

namespace HarmonicMap

private theorem g_eight_erase (f : Fin 6 → ℝ) (i : Fin 6) :
    ((∑ j, f j) - f i) ^ 2 ≤ 5 * ((∑ j, f j ^ 2) - f i ^ 2) := by
  have h := sq_sum_le_card_mul_sum_sq (s := univ.erase i) (f := f)
  rw [← sum_erase_add univ f (mem_univ i),
    ← sum_erase_add univ (fun j => f j ^ 2) (mem_univ i), add_sub_cancel_right,
    add_sub_cancel_right]
  simpa only [card_erase_of_mem (mem_univ i), card_univ, Fintype.card_fin,
    show 6 - 1 = (5 : ℕ) by rfl, Nat.cast_ofNat] using h

/-- Bounds on the sum and second moment of positive deviations and on each coordinate. -/
theorem self_g_eight_moments {r : Fin 6 → ℝ} {v : ℝ}
    (hr : ∑ i, r i = 0) (hv : ∑ i, r i ^ 2 = 7 * v) :
    let L := ∑ i, max (r i) 0
    let B := ∑ i, max (r i) 0 ^ 2
    L ^ 2 ≤ 10.5 * v ∧ L ^ 2 / 5 ≤ B ∧ ∀ i, r i ^ 2 ≤ 35 * v / 6 := by
  intro L B
  refine ⟨?_, ?_, fun i => ?_⟩
  · have hpos (i : Fin 6) : 2 * max (r i) 0 = |r i| + r i := by
      rcases le_total 0 (r i) with h | h
      · rw [max_eq_left h, abs_of_nonneg h, two_mul]
      · rw [max_eq_right h, abs_of_nonpos h, neg_add_cancel, mul_zero]
    have hL : 2 * L = ∑ i, |r i| := by
      simp only [L, mul_sum, hpos, sum_add_distrib, hr, add_zero]
    have h := sq_sum_le_card_mul_sum_sq (s := univ) (f := fun i => |r i|)
    simp only [← hL, sq_abs, hv, card_univ, Fintype.card_fin, Nat.cast_ofNat] at h
    linarith only [h]
  · obtain ⟨i, hi⟩ : ∃ i, r i ≤ 0 := by
      by_contra h
      have hp (i) : 0 < r i := lt_of_not_ge fun hi => h ⟨i, hi⟩
      exact (sum_pos (fun i _ => hp i) univ_nonempty).ne' hr
    have h := g_eight_erase (fun j => max (r j) 0) i
    rw [max_eq_right hi, zero_pow (by decide : 2 ≠ 0), sub_zero, sub_zero] at h
    unfold L B
    linarith only [h]
  · have h := g_eight_erase r i
    rw [hr, hv, zero_sub, neg_sq] at h
    linarith only [h]

end HarmonicMap
