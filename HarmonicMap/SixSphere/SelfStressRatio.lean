module

public import HarmonicMap.SixSphere.SelfEASplit
public import HarmonicMap.SixSphere.SelfStressJensen
import Mathlib.Algebra.BigOperators.Fin

/-!
# Pair ratio after separating the last axis

III.1.16, `main.tex` lines 8494–8509. The pairs on the first six
axes use their common lower bound. Jensen's inequality controls the
six pairs meeting the last axis.
-/

open Finset

public section

namespace HarmonicMap

private theorem stress_pair_split (F : Fin 7 → Fin 7 → ℝ) :
    (∑ i, ∑ j ∈ Ioi i, F i j) =
      (∑ i : Fin 6, ∑ j ∈ Ioi i, F i.castSucc j.castSucc) +
        ∑ i : Fin 6, F i.castSucc (Fin.last 6) := by
  have h {n : ℕ} (i : Fin n) : Ioi i = univ.filter fun j => i < j := by ext; simp
  have hlast (i : Fin 6) : i.castSucc < Fin.last 6 := i.isLt
  have hnot (i : Fin 7) : ¬ Fin.last 6 < i := not_lt.mpr (Fin.le_last i)
  simp only [h, sum_filter, Fin.sum_univ_castSucc (n := 6), Fin.castSucc_lt_castSucc_iff,
    hlast, hnot, ite_true, ite_false, sum_const_zero, add_zero, sum_add_distrib]

private theorem stress_six_mass {x : Fin 6 → ℝ} {y v : ℝ} (hs : ∑ i, x i = 6 * y)
    (hv : ∑ i, (x i - y) ^ 2 = 7 * v) :
    6 / 7 * v = ∑ i, ∑ j ∈ Ioi i, (x i - x j) ^ 2 / 49 := by
  have hz : ∑ i, (x i - y) = 0 := by
    rw [sum_sub_distrib, hs, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul, Nat.cast_ofNat]
    ring
  let g := fun i j => (x i - y) ^ 2 - (x i - y) * (x j - y)
  have hsum : ∑ i, ∑ j, g i j = 42 * v := by
    simp only [g, sum_sub_distrib, ← mul_sum, hz, mul_zero, sub_zero, sum_const, card_univ,
      Fintype.card_fin, nsmul_eq_mul, Nat.cast_ofNat, hv]
    ring
  have h : ∑ i, ∑ j ∈ Ioi i, (x i - x j) ^ 2 = 42 * v := by
    rw [← hsum, self_pair_sum g (by intro i; unfold g; ring)]
    exact sum_congr rfl fun i _ => sum_congr rfl fun j _ => by unfold g; ring
  simp only [← sum_div, h]
  ring

/-- **(RE)** with a lower bound on the ratios among the first six axes. -/
theorem self_stress_ratio {x : Fin 7 → ℝ} (hs : ∑ i, x i = 7) (ha : Antitone x)
    (hl : 0 ≤ x (Fin.last 6)) {R : ℝ}
    (hr : ∀ i j : Fin 6, i < j →
      R ≤ 4 * x i.castSucc * x j.castSucc / (x i.castSucc + x j.castSucc) ^ 2) :
    let l := x (Fin.last 6)
    let y := (7 - l) / 6
    6 / 7 * (spread x - (1 - l) ^ 2 / 6) * R + (1 - l) ^ 2 / 6 * (4 * y * l / (y + l) ^ 2) ≤
      spread x * pairRatio x := by
  intro l y
  let x' := fun i : Fin 6 => x i.castSucc
  have hmin (i) : l ≤ x i := ha (Fin.le_last i)
  have hl' : l ≤ 1 := by
    have h := sum_le_sum (s := univ) fun i _ => hmin i
    rw [hs, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul, Nat.cast_ofNat] at h
    linarith only [h]
  have hy : l ≤ y := by unfold y; linarith only [hl']
  have hs' : ∑ i, x' i = 6 * y := by
    rw [Fin.sum_univ_castSucc] at hs
    unfold x' y l
    linarith only [hs]
  have hv : ∑ i, (x' i - y) ^ 2 = 7 * (spread x - (1 - l) ^ 2 / 6) :=
    (self_ea_split hs hl').1
  let f := fun a b : ℝ => 4 * a * b / (a + b) ^ 2
  have hratio : spread x * pairRatio x =
      ∑ i, ∑ j ∈ Ioi i, (x i - x j) ^ 2 / 49 * f (x i) (x j) := by
    refine Eq.trans ?_ (self_pair_average_mul x f (by intro a b; unfold f; ring))
    unfold pairRatio
    split
    · rename_i h
      rw [h, zero_mul, zero_mul]
    · rfl
  rw [hratio, stress_pair_split]
  apply add_le_add
  · rw [stress_six_mass hs' hv, sum_mul]
    refine sum_le_sum fun i _ => ?_
    rw [sum_mul]
    exact sum_le_sum fun j hj => mul_le_mul_of_nonneg_left (hr i j (mem_Ioi.mp hj))
      (div_nonneg (sq_nonneg _) (by norm_num))
  · have hj := self_stress_jensen (x := x') hl hy (fun i => hmin i.castSucc)
      (by rw [Nat.cast_ofNat]; exact hs')
    rw [Nat.cast_ofNat] at hj
    calc
      _ = 6 * ((y - l) ^ 2 * f y l) / 49 := by unfold f y; ring
      _ ≤ (∑ i, (x' i - l) ^ 2 * f (x' i) l) / 49 :=
        div_le_div_of_nonneg_right hj (by norm_num)
      _ = _ := by
        rw [sum_div]
        exact sum_congr rfl fun i _ => by unfold x' l; ring

end HarmonicMap
