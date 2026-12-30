module

public import HarmonicMap.SixSphere.SelfEASplit
import HarmonicMap.SixSphere.SelfFourthMoment
import Mathlib.Algebra.BigOperators.Field
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# The six-dimensional diagonal block in (G19)

III.1.27, `main.tex` lines 10303–10327. Apply (FP) to the trace-free
diagonal and center the squares before pairing them with the first
six axes. The bound is homogeneous and also covers the zero diagonal.
-/

open Finset

public section

namespace HarmonicMap

private theorem nineteen_fourth {d : Fin 6 → ℝ} (hd : ∑ i, d i = 0) :
    ∑ i, d i ^ 4 ≤ 7 / 10 * (∑ i, d i ^ 2) ^ 2 := by
  let S := ∑ i, d i ^ 2
  have hS : 0 ≤ S := sum_nonneg fun _ _ => sq_nonneg _
  rcases hS.eq_or_lt with h | h
  · have hz (i : Fin 6) : d i = 0 := by
      have hle : d i ^ 2 ≤ S :=
        single_le_sum (f := fun j => d j ^ 2) (fun _ _ => sq_nonneg _) (mem_univ i)
      exact sq_eq_zero_iff.mp (le_antisymm (hle.trans_eq h.symm) (sq_nonneg _))
    simp [hz]
  let t := Real.sqrt (5 / 6 * S)
  have ht : 0 < t := Real.sqrt_pos.mpr (by positivity)
  have ht₂ : t ^ 2 = 5 / 6 * S := Real.sq_sqrt (by positivity)
  let z := fun i => d i / t
  have hz : ∑ i, z i = 0 := by unfold z; rw [← sum_div, hd, zero_div]
  have hz₂ : ∑ i, z i ^ 2 = (6 : ℝ) / (6 - 1) := by
    simp only [z, div_pow, ← sum_div]
    rw [div_eq_iff (pow_ne_zero 2 ht.ne'), ht₂]
    unfold S
    ring
  have hf := self_fourth_power (by decide : 3 ≤ 6) hz hz₂
  simp only [z, div_pow, ← sum_div, Nat.cast_ofNat] at hf
  refine ((div_le_iff₀ (by positivity : 0 < t ^ 4)).mp hf).trans_eq ?_
  rw [show t ^ 4 = (t ^ 2) ^ 2 by ring, ht₂]
  unfold S
  ring

/-- The variance of the squared entries of a trace-free six-diagonal. -/
theorem self_g_nineteen_fourth {d : Fin 6 → ℝ} (hd : ∑ i, d i = 0) :
    let S := ∑ i, d i ^ 2
    ∑ i, (d i ^ 2 - S / 6) ^ 2 ≤ 5 / 9 * S ^ 2 := by
  intro S
  have he (i) : (d i ^ 2 - S / 6) ^ 2 = d i ^ 4 - S / 3 * d i ^ 2 + S ^ 2 / 36 := by
    ring
  simp only [he, sum_add_distrib, sum_sub_distrib, ← mul_sum, sum_const, card_univ,
    Fintype.card_fin, nsmul_eq_mul, Nat.cast_ofNat]
  unfold S
  linarith only [nineteen_fourth hd, sq_nonneg (∑ i, d i ^ 2)]

/-- The trace-free six-diagonal block is bounded below by .670. -/
theorem self_g_nineteen_block {x : Fin 7 → ℝ} (hs : ∑ i, x i = 7)
    (hl : x (Fin.last 6) ≤ 0.10) (hv : spread x - (1 - x (Fin.last 6)) ^ 2 / 6 ≤ 0.059)
    {d : Fin 6 → ℝ} (hd : ∑ i, d i = 0) :
    0.670 * (∑ i, d i ^ 2) ≤ ∑ i, x i.castSucc * d i ^ 2 := by
  let y := (7 - x (Fin.last 6)) / 6
  let r := fun i : Fin 6 => x i.castSucc - y
  have hy : 1.15 ≤ y := by unfold y; linarith only [hl]
  have hr : ∑ i, r i = 0 := by
    rw [Fin.sum_univ_castSucc] at hs
    simp only [r, y, sum_sub_distrib, sum_const, card_univ, Fintype.card_fin,
      nsmul_eq_mul, Nat.cast_ofNat]
    linarith only [hs]
  have hr₂ : ∑ i, r i ^ 2 ≤ 7 * 0.059 :=
    (self_ea_split hs (hl.trans (by norm_num))).1.trans_le
      (mul_le_mul_of_nonneg_left hv (by norm_num))
  let S := ∑ i, d i ^ 2
  have hS : 0 ≤ S := sum_nonneg fun _ _ => sq_nonneg _
  let c := fun i => d i ^ 2 - S / 6
  have hc : ∑ i, c i ^ 2 ≤ 5 / 9 * S ^ 2 := self_g_nineteen_fourth hd
  have hcs := (sum_mul_sq_le_sq_mul_sq univ r c).trans
    (mul_le_mul hr₂ hc (sum_nonneg fun _ _ => sq_nonneg _) (by norm_num))
  have h : -(∑ i, r i * c i) ≤ 0.48 * S := by
    apply le_of_sq_le_sq _ (by positivity)
    rw [neg_sq]
    linarith only [hcs, sq_nonneg S]
  have he : ∑ i, r i * c i = (∑ i, x i.castSucc * d i ^ 2) - y * S := by
    simp only [c, mul_sub, sum_sub_distrib, ← sum_mul, hr, zero_mul, sub_zero]
    simp only [r, sub_mul, sum_sub_distrib, ← mul_sum, S]
  rw [he] at h
  change 0.670 * S ≤ _
  linarith only [h, mul_le_mul_of_nonneg_right hy hS]

end HarmonicMap
