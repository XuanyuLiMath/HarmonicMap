module

public import HarmonicMap.SixSphere.SelfStressRatio
import Mathlib.Algebra.BigOperators.Fin

/-!
# Pair ratio for the last two axes in (G10)

III.1.17, `main.tex` lines 8562–8587. Apply (RE) twice, first to
the six pairs meeting the last axis and then to the five pairs
meeting the next axis among the first six. The latter estimate
uses the lower bound 1.262 on the mean of the first five axes.
-/

open Finset

public section

namespace HarmonicMap

private theorem g_ten_split {n : ℕ} (F : Fin (n + 1) → Fin (n + 1) → ℝ) :
    (∑ i, ∑ j ∈ Ioi i, F i j) =
      (∑ i : Fin n, ∑ j ∈ Ioi i, F i.castSucc j.castSucc) +
        ∑ i : Fin n, F i.castSucc (Fin.last n) := by
  have h {k : ℕ} (i : Fin k) : Ioi i = univ.filter fun j => i < j := by ext; simp
  have hlast (i : Fin n) : i.castSucc < Fin.last n := i.isLt
  have hnot (i : Fin (n + 1)) : ¬ Fin.last n < i := not_lt.mpr (Fin.le_last i)
  simp only [h, sum_filter, Fin.sum_univ_castSucc (n := n), Fin.castSucc_lt_castSucc_iff,
    hlast, hnot, ite_true, ite_false, sum_const_zero, add_zero, sum_add_distrib]

private theorem g_ten_jensen {n : ℕ} {x : Fin n → ℝ} {l a y : ℝ}
    (hl : 0 ≤ l) (ha : 0 < a) (hla : l ≤ a) (hay : a ≤ y)
    (hx : ∀ i, l ≤ x i) (hs : ∑ i, x i = (n : ℝ) * y) :
    (n : ℝ) * ((a - l) ^ 2 * (4 * a * l / (a + l) ^ 2)) / 49 ≤
      ∑ i, (x i - l) ^ 2 / 49 * (4 * x i * l / (x i + l) ^ 2) := by
  have hy := ha.trans_le hay
  have h : (a - l) / (a + l) ≤ (y - l) / (y + l) := by
    rw [div_le_div_iff₀ (by positivity) (by positivity)]
    linarith only [mul_le_mul_of_nonneg_right hay hl]
  have hm : (a - l) ^ 2 * (4 * a * l / (a + l) ^ 2) ≤
      (y - l) ^ 2 * (4 * y * l / (y + l) ^ 2) := by
    calc
      _ = ((a - l) / (a + l)) ^ 2 * (4 * a * l) := by rw [div_pow]; ring
      _ ≤ ((y - l) / (y + l)) ^ 2 * (4 * y * l) := by
        have h0 := sub_nonneg.mpr hla
        gcongr
      _ = _ := by rw [div_pow]; ring
  have hj := self_stress_jensen hl (hla.trans hay) hx hs
  have hh := (mul_le_mul_of_nonneg_left hm (Nat.cast_nonneg n)).trans hj
  refine (div_le_div_of_nonneg_right hh (by norm_num : (0 : ℝ) ≤ 49)).trans_eq ?_
  rw [sum_div]
  exact sum_congr rfl fun i _ => by ring

private theorem g_ten_five {a : ℝ} (ha : 0.26 ≤ a) (ha' : a ≤ 0.53) :
    0.0455 ≤ 5 * ((1.262 - a) ^ 2 * (4 * 1.262 * a / (1.262 + a) ^ 2)) / 49 := by
  have ha0 : 0 < a := by linarith only [ha]
  have h := mul_nonneg (sub_nonneg.mpr ha) (sub_nonneg.mpr ha')
  field_simp
  linarith only [ha, ha', h, mul_nonneg (sub_nonneg.mpr ha') h]

private theorem g_ten_six {l : ℝ} (hl : 0 ≤ l) (hl' : l ≤ 0.16) :
    0.31 * l ≤ 6 * ((1.14 - l) ^ 2 * (4 * 1.14 * l / (1.14 + l) ^ 2)) / 49 := by
  field_simp
  linarith only [hl, mul_le_mul_of_nonneg_left hl' hl, mul_nonneg hl (sq_nonneg (l - 0.16))]

/-- The lower bound on `d R` from the two smallest axes, including a zero last axis. -/
theorem self_g_ten_ratio {x : Fin 7 → ℝ} (hs : ∑ i, x i = 7) (ha : Antitone x)
    (hl : 0 ≤ x (Fin.last 6)) (hl' : x (Fin.last 6) ≤ 0.16)
    (h₆ : 0.26 ≤ x 5) (h₆' : x 5 ≤ 0.53) :
    0.0455 + 0.31 * x (Fin.last 6) ≤ spread x * pairRatio x := by
  let f := fun a b : ℝ => 4 * a * b / (a + b) ^ 2
  have hr : spread x * pairRatio x =
      ∑ i, ∑ j ∈ Ioi i, (x i - x j) ^ 2 / 49 * f (x i) (x j) := by
    refine Eq.trans ?_ (self_pair_average_mul x f (by intro a b; unfold f; ring))
    unfold pairRatio
    split
    · rename_i h
      rw [h, zero_mul, zero_mul]
    · rfl
  have hx (i) : 0 ≤ x i := hl.trans (ha (Fin.le_last i))
  let y := (7 - x (Fin.last 6)) / 6
  let w := (7 - x (Fin.last 6) - x 5) / 5
  rw [Fin.sum_univ_castSucc] at hs
  have hs6 : ∑ i : Fin 6, x i.castSucc = (6 : ℝ) * y := by
    unfold y
    linarith only [hs]
  rw [Fin.sum_univ_castSucc] at hs
  have hs5 : ∑ i : Fin 5, x i.castSucc.castSucc = (5 : ℝ) * w := by
    change (∑ i : Fin 5, x i.castSucc.castSucc) + x 5 + x (Fin.last 6) = 7 at hs
    unfold w
    linarith only [hs]
  have h5 := g_ten_jensen (x := fun i : Fin 5 => x i.castSucc.castSucc) (hx 5)
    (by norm_num : (0 : ℝ) < 1.262) (by linarith only [h₆'])
    (show 1.262 ≤ w by unfold w; linarith only [hl', h₆'])
    (fun i => ha (show i.castSucc.castSucc ≤ (5 : Fin 7) from i.isLt.le))
    (by rw [Nat.cast_ofNat]; exact hs5)
  have h6 := g_ten_jensen (x := fun i : Fin 6 => x i.castSucc) hl
    (by norm_num : (0 : ℝ) < 1.14) (by linarith only [hl'])
    (show 1.14 ≤ y by unfold y; linarith only [hl'])
    (fun i => ha (Fin.le_last i.castSucc)) (by rw [Nat.cast_ofNat]; exact hs6)
  rw [Nat.cast_ofNat] at h5 h6
  rw [hr, g_ten_split, g_ten_split]
  refine add_le_add ((g_ten_five h₆ h₆').trans (h5.trans (le_add_of_nonneg_left ?_)))
    ((g_ten_six hl hl').trans h6)
  refine sum_nonneg fun i _ => sum_nonneg fun j _ => ?_
  unfold f
  exact mul_nonneg (by positivity)
    (div_nonneg (mul_nonneg (mul_nonneg (by norm_num) (hx _)) (hx _)) (sq_nonneg _))

end HarmonicMap
