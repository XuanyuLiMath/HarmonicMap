module

public import Mathlib.Basic.Real.Basic
public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.Order.Interval.Finset.Fin
import Mathlib.Tactic.Ring

/-!
# Pairs meeting the seventh axis in (LR)

III.1.19, `main.tex` lines 8870–8900. The centered deviations sum
to zero, so their pairing with the differences from the last axis
equals the sum of their squares.
-/

open Finset

public section

namespace HarmonicMap

/-- Separate the first six axes from the six pairs incident to the last axis. -/
theorem self_lr_split (F : Fin 7 → Fin 7 → ℝ) :
    (∑ i, ∑ j ∈ Ioi i, F i j) =
      (∑ i : Fin 6, ∑ j ∈ Ioi i, F i.castSucc j.castSucc) +
        ∑ i : Fin 6, F i.castSucc (Fin.last 6) := by
  have h {n : ℕ} (i : Fin n) : Ioi i = univ.filter fun j => i < j := by ext; simp
  have hlast (i : Fin 6) : i.castSucc < Fin.last 6 := i.isLt
  have hnot (i : Fin 7) : ¬ Fin.last 6 < i := not_lt.mpr (Fin.le_last i)
  simp only [h, sum_filter, Fin.sum_univ_castSucc (n := 6), Fin.castSucc_lt_castSucc_iff,
    hlast, hnot, ite_true, ite_false, sum_const_zero, add_zero, sum_add_distrib]

/-- **III.1.19, (LR).** The exact change of cost on the six incident
pairs, retaining the weighted square and allowing coincident axes. -/
theorem self_lr_incident {z : Fin 6 → ℝ} {y v : ℝ} (hs : ∑ i, z i = 6 * y)
    (hv : ∑ i, (z i - y) ^ 2 = 7 * v) (ℓ L p a : ℝ) (H : Fin 6 → ℝ) :
    let d := fun i => z i - ℓ
    let r := fun i => z i - y
    let D := fun i => L * d i + p * r i
    (∑ i, (d i ^ 2 * (L ^ 2 - 2 * a * L + 2 / 3 * a ^ 2) -
      (D i ^ 2 - 2 * a * D i * d i + 2 / 3 * a ^ 2 * d i ^ 2 -
        (3 * D i - 2 * a * d i) ^ 2 / 3 * H i))) =
      7 * v * (-(2 * (L - a) * p) - p ^ 2) +
        1 / 3 * ∑ i, H i * ((3 * L - 2 * a) * d i + 3 * p * r i) ^ 2 := by
  intro d r D
  have h₀ : ∑ i, r i = 0 := by
    unfold r
    rw [sum_sub_distrib, hs, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul,
      Nat.cast_ofNat, sub_self]
  have h₂ : ∑ i, r i ^ 2 = 7 * v := hv
  have hrd : ∑ i, r i * d i = 7 * v := by
    calc
      _ = ∑ i, (r i ^ 2 + (y - ℓ) * r i) := by
        exact sum_congr rfl fun i _ => by unfold r d; ring
      _ = _ := by rw [sum_add_distrib, ← mul_sum, h₂, h₀, mul_zero, add_zero]
  calc
    _ = ∑ i, (-(2 * (L - a) * p) * (r i * d i) - p ^ 2 * r i ^ 2 +
        1 / 3 * (H i * ((3 * L - 2 * a) * d i + 3 * p * r i) ^ 2)) := by
      exact sum_congr rfl fun i _ => by unfold D; ring
    _ = _ := by
      rw [sum_add_distrib, sum_sub_distrib, ← mul_sum, ← mul_sum, ← mul_sum, hrd, h₂]
      ring

end HarmonicMap
