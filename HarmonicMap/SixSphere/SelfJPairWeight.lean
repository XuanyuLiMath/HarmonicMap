module

public import HarmonicMap.SixSphere.SelfEASplit
import HarmonicMap.SixSphere.Exclusion
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Pair weights in the first two comparisons of III.1.12

`main.tex` lines 7483–7501 and 7529–7538. For a small last axis, use (EA6)
on the first six axes and the endpoint estimate on all remaining pairs.
-/

open Finset

public section

namespace HarmonicMap

/-- The endpoint bound for an ordered pair of axes in `[l, 2]`. -/
private theorem j_pair_endpoint {l a b : ℝ} (hl : 0 ≤ l) (hb : l ≤ b) (hba : b ≤ a)
    (ha : a ≤ 2) : 8 * l / (2 + l) ^ 2 ≤ 4 * a * b / (a + b) ^ 2 := by
  have hb0 := hl.trans hb
  have ha0 := hb0.trans hba
  rcases hl.eq_or_lt with h | h
  · rw [← h, mul_zero, zero_div]
    positivity
  have hb' := h.trans_le hb
  rw [div_le_div_iff₀ (by positivity) (by positivity)]
  have h₁ : l * a ≤ 2 * b := by
    rw [mul_comm l]
    exact mul_le_mul ha hb hl (by norm_num)
  have h₂ : l * b ≤ 2 * a :=
    mul_le_mul (hb.trans (hba.trans ha)) hba hb0 (by norm_num)
  linarith only [mul_nonneg (sub_nonneg.mpr h₁) (sub_nonneg.mpr h₂)]

/-- Total weight of the six pairs meeting the last axis, before dividing by the spread. -/
private theorem j_last_weight {x : Fin 7 → ℝ} (hs : ∑ i, x i = 7) :
    let l := x (Fin.last 6)
    let v := spread x - (1 - l) ^ 2 / 6
    spread x - 6 / 7 * v = ∑ i : Fin 6, (x i.castSucc - l) ^ 2 / 49 := by
  intro l v
  have h (a : ℝ) : (a - l) ^ 2 = (a - 1) ^ 2 + 2 * (1 - l) * a + (l ^ 2 - 1) := by
    ring
  have hw : (∑ i, (x i - l) ^ 2) / 49 = spread x - 6 / 7 * v := by
    simp only [h, sum_add_distrib, ← mul_sum, hs, sum_const, card_univ, Fintype.card_fin,
      nsmul_eq_mul, Nat.cast_ofNat]
    unfold v spread
    ring
  rw [← hw, Fin.sum_univ_castSucc, show x (Fin.last 6) = l from rfl, sub_self, zero_pow
    (by decide : 2 ≠ 0), add_zero, sum_div]

/-- The two lower bounds for `d R` used in (J1) and (J2), including zero spread. -/
theorem self_j_pair_weight {x : Fin 7 → ℝ} (hx : ∀ i, 0 ≤ x i) (hs : ∑ i, x i = 7)
    (hanti : Antitone x) (hX : x 0 ≤ 2) :
    let l := x (Fin.last 6)
    let v := spread x - (1 - l) ^ 2 / 6
    let t := Real.sqrt (35 * v / 6) / ((7 - l) / 6)
    (0.10 ≤ l → 0.181 * spread x ≤ spread x * pairRatio x) ∧
      (t < 1 → 6 / 7 * v * (4 * (1 - t) * (1 + t / 5) / (2 - 4 * t / 5) ^ 2) +
        (spread x - 6 / 7 * v) * (8 * l / (2 + l) ^ 2) ≤ spread x * pairRatio x) := by
  intro l v t
  have hlo (i) : l ≤ x i := hanti (Fin.le_last i)
  have hhi (i) : x i ≤ 2 := (hanti (Fin.zero_le i)).trans hX
  constructor
  · intro hl
    have hw : 0.181 * spread x =
        ∑ i, ∑ j ∈ Ioi i, (x i - x j) ^ 2 / 49 * 0.181 := by
      simp only [← sum_mul, ← sum_div, sum_pair_sq hs]
      ring
    rw [hw, pairRatio]
    split
    · rename_i h
      rw [← hw, h, mul_zero, zero_mul]
    rw [self_pair_average_mul _ _ (fun a b => by ring)]
    refine sum_le_sum fun i _ => sum_le_sum fun j hj => mul_le_mul_of_nonneg_left ?_
      (by positivity)
    exact le_trans (by norm_num : (0.181 : ℝ) ≤ 8 * 0.10 / (2 + 0.10) ^ 2)
      (j_pair_endpoint (by norm_num) (hl.trans (hlo j)) (hanti (mem_Ioi.mp hj).le) (hhi i))
  · intro ht
    have hl : l ≤ 1 := by
      have h : ∑ _ : Fin 7, l ≤ ∑ i, x i := sum_le_sum fun i _ => hlo i
      simp only [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul, Nat.cast_ofNat, hs] at h
      linarith only [h]
    refine le_trans (add_le_add le_rfl ?_) ((self_ea_split hs hl).2 ht)
    rw [j_last_weight hs, sum_mul]
    refine sum_le_sum fun i _ => mul_le_mul_of_nonneg_left ?_ (by positivity)
    exact j_pair_endpoint (hx _) le_rfl (hlo i.castSucc) (hhi i.castSucc)

end HarmonicMap
