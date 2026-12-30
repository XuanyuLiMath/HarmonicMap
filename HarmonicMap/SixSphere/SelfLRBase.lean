module

public import HarmonicMap.Defs.CubicCoupling
import HarmonicMap.SixSphere.SelfPairSum
import HarmonicMap.SixSphere.SpreadBasic
import HarmonicMap.SixSphere.OddReserveSums
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# The reference row cost for (LR)

In `main.tex` III.1.19, lines 8868–8904, assign each row its own
square term and half the squared difference. The resulting change
vanishes on the diagonal, including at a zero axis.
-/

open Finset

public section

namespace HarmonicMap

/-- The row cost and the pairwise savings recover the reference cost at the common shift. -/
theorem self_lr_base {x : Fin 7 → ℝ} (hx : ∀ i, 0 ≤ x i) (hs : ∑ i, x i = 7)
    (F : Fin 7 → Fin 7 → ℝ) (L : ℝ) :
    let a := L * spreadGain x
    let B := fun i j => (x i - x j) ^ 2 * (L ^ 2 - 2 * a * L + 2 / 3 * a ^ 2) +
      a ^ 2 * (x i ^ 2 + x j ^ 2) / 3
    let C := fun i j => x i * ((x i - x j) * F i j - a * x i) ^ 2 / (x i + 2 * x j)
    rowCost x F a + (∑ i, ∑ j ∈ Ioi i, (B i j - (C i j + C j i))) =
      49 * spread x * L ^ 2 * (1 - spreadGain x) := by
  intro a B C
  let U := L ^ 2 - 2 * a * L + 2 / 3 * a ^ 2
  let g := fun i j => U / 2 * (x i - x j) ^ 2 + a ^ 2 / 3 * x i ^ 2 - C i j
  have hdiag (i) : g i i = 0 := by
    unfold g C
    rcases (hx i).eq_or_lt with h | h
    · simp [← h]
    · field_simp
      ring
  have hpair (i j) : g i j + g j i = B i j - (C i j + C j i) := by
    unfold g B U
    ring
  have hp := self_pair_sum g hdiag
  simp only [hpair] at hp
  have hs2 : ∑ i, x i ^ 2 = 7 + 7 * spread x := by
    rw [spread]
    simp only [sub_sq, one_pow, mul_one, sum_add_distrib, sum_sub_distrib, ← mul_sum,
      hs, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul, Nat.cast_ofNat]
    ring
  have hA : spreadGain x * (9 + 23 * spread x) = 21 * spread x := by
    have hd := spread_nonneg x
    rw [spreadGain, div_mul_cancel₀ _ (by positivity)]
  rw [← hp]
  change 2 / 3 * a ^ 2 * (∑ i, x i ^ 2) + (∑ i, ∑ j, C i j) + (∑ i, ∑ j, g i j) = _
  simp only [g, sum_sub_distrib, sum_add_distrib, ← mul_sum, sum_const, card_univ,
    Fintype.card_fin, nsmul_eq_mul, Nat.cast_ofNat, sum_sum_sq_sub x hs, hs2]
  unfold U a
  linear_combination 7 / 3 * L ^ 2 * spreadGain x * hA

end HarmonicMap
