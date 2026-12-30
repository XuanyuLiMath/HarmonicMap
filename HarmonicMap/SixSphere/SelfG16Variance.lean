module

public import HarmonicMap.Defs.SixSphere
import HarmonicMap.SixSphere.SelfEASplit
import HarmonicMap.SixSphere.SelfG8Moments
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Variance of the first six singular values

III.1.24, `main.tex` lines 9895–9928, (VS). The interpolation error
factors after substituting the square root, so the argument also
covers zero variance with coincident interpolation nodes.
-/

open Finset
open scoped Real

public section

namespace HarmonicMap

private theorem g_sixteen_interpolation {a : Fin 6 → ℝ} {A B : ℝ}
    (hA : 0 ≤ A) (hB : 0 < B) (ha : ∀ i, A ≤ a i)
    (hs₂ : ∑ i, a i ^ 2 = A ^ 2 + 5 * B ^ 2)
    (hs₄ : ∑ i, (a i ^ 2) ^ 2 = (A ^ 2) ^ 2 + 5 * (B ^ 2) ^ 2) :
    let m := (∑ i, a i) / 6
    (∑ i, (a i - m) ^ 2) / 7 ≤ 5 * (B - A) ^ 2 / 42 := by
  intro m
  have h : 0 ≤ ∑ i, ((a i ^ 2) ^ 2 - (A ^ 2 + 2 * A * B + 3 * B ^ 2) * a i ^ 2 +
      2 * B * (A + B) ^ 2 * a i - A * B ^ 2 * (A + 2 * B)) := by
    refine sum_nonneg fun i _ => ?_
    have hi := hA.trans (ha i)
    have he : 0 ≤ (a i - A) * (a i - B) ^ 2 * (a i + A + 2 * B) :=
      mul_nonneg (mul_nonneg (sub_nonneg.mpr (ha i)) (sq_nonneg _)) (by positivity)
    linarith only [he]
  simp only [sum_sub_distrib, sum_add_distrib, ← mul_sum, hs₂, hs₄, sum_const, card_univ,
    Fintype.card_fin, nsmul_eq_mul, Nat.cast_ofNat] at h
  have hm : A + 5 * B ≤ ∑ i, a i := by
    apply le_of_mul_le_mul_left _ (show 0 < 2 * B * (A + B) ^ 2 by positivity)
    linarith only [h]
  have hvar (t : ℝ) : (t - m) ^ 2 = t ^ 2 - 2 * m * t + m ^ 2 := by ring
  simp only [hvar, sum_add_distrib, sum_sub_distrib, ← mul_sum, hs₂, sum_const,
    card_univ, Fintype.card_fin, nsmul_eq_mul, Nat.cast_ofNat]
  unfold m
  linarith only [pow_le_pow_left₀ (by positivity) hm 2]

private theorem g_sixteen_denominator {y b : ℝ} (hy : 1.15 ≤ y)
    (hb : 0 ≤ b) (hb' : b ≤ 0.587) :
    1 ≤ 0.29 * (√(y - b) + √(y + b / 5)) ^ 2 := by
  have h : 1.86 ≤ √(y - b) + √(y + b / 5) := by
    rcases le_total b 0.5 with h | h
    · have h₁ : 0.80 ≤ √(y - b) := Real.le_sqrt_of_sq_le (by linarith only [h, hy])
      have h₂ : 1.06 ≤ √(y + b / 5) := Real.le_sqrt_of_sq_le (by linarith only [hb, hy])
      linarith only [h₁, h₂]
    · have h₁ : 0.75 ≤ √(y - b) := Real.le_sqrt_of_sq_le (by linarith only [hb', hy])
      have h₂ : 1.11 ≤ √(y + b / 5) := Real.le_sqrt_of_sq_le (by linarith only [h, hy])
      linarith only [h₁, h₂]
  linarith only [pow_le_pow_left₀ (by norm_num) h 2]

/-- Both inequalities in (VS), including the sharp interpolation denominator. -/
theorem self_g_sixteen_vs {x α : Fin 7 → ℝ} {s : ℝ} (hs : 0 < s)
    (hsum : ∑ i, x i = 7) (hα : ∀ i, 0 ≤ α i) (hx : ∀ i, α i ^ 2 = s * x i)
    (hl' : x (Fin.last 6) ≤ 0.10) (hv' : spread x - (1 - x (Fin.last 6)) ^ 2 / 6 ≤ 0.059) :
    let m := (∑ i : Fin 6, α i.castSucc) / 6
    let V := (∑ i : Fin 6, (α i.castSucc - m) ^ 2) / 7
    let y := (7 - x (Fin.last 6)) / 6
    let v := spread x - (1 - x (Fin.last 6)) ^ 2 / 6
    let b := √(35 * v / 6)
    V / s ≤ v / (√(y - b) + √(y + b / 5)) ^ 2 ∧
      v / (√(y - b) + √(y + b / 5)) ^ 2 ≤ 0.29 * v := by
  intro m V y v b
  let r := fun i : Fin 6 => x i.castSucc - y
  have h₁ : ∑ i : Fin 6, x i.castSucc = 6 * y := by
    rw [Fin.sum_univ_castSucc] at hsum
    unfold y
    linarith only [hsum]
  have hr : ∑ i, r i = 0 := by
    simp only [r, sum_sub_distrib, h₁, sum_const, card_univ, Fintype.card_fin,
      nsmul_eq_mul, Nat.cast_ofNat, sub_self]
  have hr' : ∑ i, r i ^ 2 = 7 * v := (self_ea_split hsum (hl'.trans (by norm_num))).1
  have hv : 0 ≤ v := by
    have h : 0 ≤ 7 * v := hr' ▸ sum_nonneg fun i _ => sq_nonneg (r i)
    linarith only [h]
  have hb : 0 ≤ b := Real.sqrt_nonneg _
  have hb₂ : b ^ 2 = 35 * v / 6 := Real.sq_sqrt (by positivity)
  have hb' : b ≤ 0.587 := le_of_sq_le_sq (by
    change v ≤ 0.059 at hv'
    linarith only [hv', hb₂]) (by norm_num)
  have hy : 1.15 ≤ y := by unfold y; linarith only [hl']
  let A := √(y - b)
  let B := √(y + b / 5)
  have hA : 0 ≤ A := Real.sqrt_nonneg _
  have hB : 0 < B := Real.sqrt_pos.mpr (by linarith only [hy, hb])
  have hA₂ : A ^ 2 = y - b := Real.sq_sqrt (by linarith only [hy, hb'])
  have hB₂ : B ^ 2 = y + b / 5 := Real.sq_sqrt (by linarith only [hy, hb])
  have hD : 0 < (A + B) ^ 2 := by positivity
  refine ⟨?_, ?_⟩
  · have ha (i : Fin 6) : √s * A ≤ α i.castSucc := by
      have h : r i ^ 2 ≤ b ^ 2 := hb₂.symm ▸ (self_g_eight_moments hr hr').2.2 i
      have hi : -r i ≤ b := le_of_sq_le_sq (by rw [neg_sq]; exact h) hb
      apply le_of_sq_le_sq _ (hα _)
      rw [mul_pow, Real.sq_sqrt hs.le, hA₂, hx]
      apply mul_le_mul_of_nonneg_left _ hs.le
      unfold r at hi
      linarith only [hi]
    have h₂ : ∑ i : Fin 6, x i.castSucc ^ 2 = 7 * v + 6 * y ^ 2 := by
      have ht (t : ℝ) : (t - y) ^ 2 = t ^ 2 - 2 * y * t + y ^ 2 := by ring
      simp only [r, ht, sum_add_distrib, sum_sub_distrib, ← mul_sum, h₁, sum_const,
        card_univ, Fintype.card_fin, nsmul_eq_mul, Nat.cast_ofNat] at hr'
      linarith only [hr']
    have hV : V ≤ 5 * (√s * B - √s * A) ^ 2 / 42 := by
      refine g_sixteen_interpolation (a := fun i : Fin 6 => α i.castSucc)
        (by positivity) (by positivity) ha ?_ ?_
      · simp only [hx, mul_pow, Real.sq_sqrt hs.le, hA₂, hB₂, ← mul_sum, h₁]
        ring
      · simp only [hx, mul_pow, Real.sq_sqrt hs.le, hA₂, hB₂, ← mul_sum, h₂]
        rw [show 7 * v = 6 / 5 * b ^ 2 by linarith only [hb₂]]
        ring
    rw [div_le_div_iff₀ hs hD]
    refine (mul_le_mul_of_nonneg_right hV hD.le).trans_eq ?_
    rw [← mul_sub, mul_pow, Real.sq_sqrt hs.le]
    calc
      _ = 5 * s / 42 * (B ^ 2 - A ^ 2) ^ 2 := by ring
      _ = 5 * s / 42 * ((6 / 5) ^ 2 * b ^ 2) := by rw [hB₂, hA₂]; ring
      _ = _ := by rw [hb₂]; ring
  · rw [div_le_iff₀ hD]
    linarith only [mul_le_mul_of_nonneg_left (g_sixteen_denominator hy hb hb') hv]

/-- The numerical consequence of (VS) used for geometric displacement. -/
theorem self_g_sixteen_variance {x α : Fin 7 → ℝ} {s : ℝ} (hs : 0 < s)
    (hsum : ∑ i, x i = 7) (hα : ∀ i, 0 ≤ α i) (hx : ∀ i, α i ^ 2 = s * x i)
    (_hl : 0 ≤ x (Fin.last 6)) (hl' : x (Fin.last 6) ≤ 0.10)
    (hv' : spread x - (1 - x (Fin.last 6)) ^ 2 / 6 ≤ 0.059) :
    let m := (∑ i : Fin 6, α i.castSucc) / 6
    let V := (∑ i : Fin 6, (α i.castSucc - m) ^ 2) / 7
    V ≤ 0.29 * s * (spread x - (1 - x (Fin.last 6)) ^ 2 / 6) := by
  obtain ⟨h₁, h₂⟩ := self_g_sixteen_vs hs hsum hα hx hl' hv'
  rw [mul_right_comm]
  exact (div_le_iff₀ hs).mp (h₁.trans h₂)

end HarmonicMap
