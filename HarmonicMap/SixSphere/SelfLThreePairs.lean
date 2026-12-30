module

public import HarmonicMap.SixSphere.SelfPairSum
import HarmonicMap.SixSphere.Exclusion
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Pair-ratio bounds for (L3)

III.1.15, `main.tex` lines 8080–8118. When the last axis is small,
the other six still have a uniform lower bound and their pairs carry
at least two sevenths of the weight.
-/

open Finset

public section

namespace HarmonicMap

variable {x : Fin 7 → ℝ}

/-- The variance bound for the sum of the last two axes in (L3). -/
theorem self_l_three_small_pair (hs : ∑ i, x i = 7) (hd : spread x ≤ 0.30) :
    0.2679 ≤ x 5 + x (Fin.last 6) := by
  change 0.2679 ≤ x 5 + x 6
  simp only [spread, Fin.sum_univ_seven] at hs hd
  linarith only [hs, hd, sq_nonneg (x 0 - 1.34642), sq_nonneg (x 1 - 1.34642),
    sq_nonneg (x 2 - 1.34642), sq_nonneg (x 3 - 1.34642), sq_nonneg (x 4 - 1.34642),
    sq_nonneg (x 5 - 0.13395), sq_nonneg (x 6 - 0.13395)]

private theorem l_three_last (hs : ∑ i, x i = 7) (hanti : Antitone x)
    (hX : x 0 ≤ 1.89) (hd : 0.25 ≤ spread x) : x (Fin.last 6) ≤ 0.72 := by
  by_contra! hl
  have h (i : Fin 7) : 0 ≤ (1.89 - x i) * (x i - 0.72) :=
    mul_nonneg (sub_nonneg.mpr ((hanti (Fin.zero_le i)).trans hX))
      (sub_nonneg.mpr (hl.le.trans (hanti (Fin.le_last i))))
  have hsum := sum_nonneg (s := univ) fun i _ => h i
  simp only [spread, Fin.sum_univ_seven] at hs hd hsum
  linarith only [hs, hd, hsum]

private theorem l_three_endpoint {a b m : ℝ} (hm : 0 < m) (hb : m ≤ b)
    (hba : b ≤ a) (ha : a ≤ 1.89) :
    4 * m * 1.89 / (1.89 + m) ^ 2 ≤ 4 * a * b / (a + b) ^ 2 := by
  have hb' := hm.trans_le hb
  have ha' := hb'.trans_le hba
  rw [div_le_div_iff₀ (by positivity) (by positivity)]
  have h₁ : m * a ≤ 1.89 * b := by
    rw [mul_comm m]
    exact mul_le_mul ha hb hm.le (by norm_num)
  have h₂ : m * b ≤ 1.89 * a :=
    mul_le_mul (hb.trans (hba.trans ha)) hba hb'.le (by norm_num)
  linarith only [mul_nonneg (sub_nonneg.mpr h₁) (sub_nonneg.mpr h₂)]

private theorem l_three_last_weight (hs : ∑ i, x i = 7) (l : ℝ) :
    ∑ i, (x i - l) ^ 2 / 49 = (spread x + (1 - l) ^ 2) / 7 := by
  have h (a : ℝ) : (a - l) ^ 2 = (a - 1) ^ 2 + 2 * (1 - l) * a + (l ^ 2 - 1) := by ring
  rw [← sum_div]
  simp only [h, sum_add_distrib, ← mul_sum, hs, sum_const, card_univ, Fintype.card_fin,
    nsmul_eq_mul, Nat.cast_ofNat]
  unfold spread
  ring

/-- Allow a smaller lower bound on the pairs meeting the last axis. -/
private theorem l_three_weight (hs : ∑ i, x i = 7) (hd : 0 < spread x)
    {c r : ℝ} (hr : 0 ≤ r)
    (h : ∀ i j : Fin 7, i < j →
      c ≤ 4 * x i * x j / (x i + x j) ^ 2 + (if j = Fin.last 6 then r else 0)) :
    spread x * c ≤ spread x * pairRatio x + (spread x + (1 - x (Fin.last 6)) ^ 2) / 7 * r := by
  have hw : spread x * c = ∑ i, ∑ j ∈ Ioi i, (x i - x j) ^ 2 / 49 * c := by
    simp only [← sum_mul, ← sum_div, sum_pair_sq hs]
    ring
  rw [hw, pairRatio, ite_eq_right hd.ne', self_pair_average_mul _ _ (fun a b => by ring),
    ← l_three_last_weight hs, sum_mul, ← sum_add_distrib]
  refine sum_le_sum fun i _ => ?_
  refine le_trans (sum_le_sum fun j hj => mul_le_mul_of_nonneg_left (h i j (mem_Ioi.mp hj))
    (by positivity : 0 ≤ (x i - x j) ^ 2 / 49)) ?_
  simp only [mul_add, sum_add_distrib, mul_ite, mul_zero, sum_ite_eq']
  apply add_le_add le_rfl
  split
  · exact le_rfl
  · positivity

/-- **III.1.15, (L3).** Bounds for a single variation and for a pair on the two smallest axes. -/
theorem self_l_three_pairs (hx : ∀ i, 0 ≤ x i) (hs : ∑ i, x i = 7) (hanti : Antitone x)
    (hX : x 0 ≤ 1.89) (hd : 0.25 ≤ spread x) (hd' : spread x ≤ 0.30) :
    let l := x (Fin.last 6)
    let R := pairRatio x
    l ≤ 0.72 ∧ (0.20 ≤ l → 0.34 ≤ R) ∧ (5 / 14 ≤ l → 0.53 ≤ R) ∧
      (0.60 ≤ l → 0.73 ≤ R) ∧ 0.070 ≤ R := by
  intro l R
  have hd0 : 0 < spread x := by linarith only [hd]
  have hl : l ≤ 0.72 := l_three_last hs hanti hX hd
  have hhi (i) : x i ≤ 1.89 := (hanti (Fin.zero_le i)).trans hX
  have hb {m c : ℝ} (hm : 0 < m) (hml : m ≤ l)
      (hc : c ≤ 4 * m * 1.89 / (1.89 + m) ^ 2) : c ≤ R := by
    have h := l_three_weight hs hd0 (c := c) (r := 0) le_rfl fun i j hij => by
      rw [ite_self, add_zero]
      exact hc.trans (l_three_endpoint hm (hml.trans (hanti (Fin.le_last j)))
        (hanti hij.le) (hhi i))
    rw [mul_zero, add_zero] at h
    exact (mul_le_mul_iff_right₀ hd0).mp h
  refine ⟨hl, fun h => hb (by norm_num) h (by norm_num),
    fun h => hb (by norm_num) h (by norm_num), fun h => hb (by norm_num) h (by norm_num), ?_⟩
  have h5 : 0.1339 ≤ x 5 := by
    linarith only [self_l_three_small_pair hs hd', hanti (Fin.le_last 5)]
  have hw := l_three_weight hs hd0 (c := 0.246) (r := 0.246) (by norm_num) fun i j hij => by
    split
    · exact le_add_of_nonneg_left (div_nonneg
        (mul_nonneg (mul_nonneg (by norm_num) (hx i)) (hx j)) (sq_nonneg _))
    · rename_i hj
      have hj5 : j ≤ 5 := (show ∀ k : Fin 7, k ≠ Fin.last 6 → k ≤ 5 by decide) j hj
      rw [add_zero]
      exact le_trans (by norm_num : (0.246 : ℝ) ≤ 4 * 0.1339 * 1.89 / (1.89 + 0.1339) ^ 2)
        (l_three_endpoint (by norm_num) (h5.trans (hanti hj5)) (hanti hij.le) (hhi i))
  have hl2 : (1 - l) ^ 2 ≤ 1 := by
    have hl0 : 0 ≤ l := hx _
    nlinarith only [hl, hl0]
  apply (mul_le_mul_iff_right₀ hd0).mp
  change spread x * 0.070 ≤ spread x * pairRatio x
  unfold l at hl2
  linarith only [hd, hw, hl2]

end HarmonicMap
