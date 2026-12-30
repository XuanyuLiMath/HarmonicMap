module

public import HarmonicMap.SixSphere.SelfCenteredMoments
import Mathlib.Algebra.BigOperators.Fin

/-!
# The diagonal trial for (G15)

III.1.23, `main.tex` lines 9583–9599. Retain the centered moments
on the first six axes and set the last coefficient to .07. The last
axis contributes explicitly to each moment, even if its weight is zero.
-/

open Finset

public section

namespace HarmonicMap

private theorem g_fifteen_entry {x y τ : ℝ} (hx : 0.563 ≤ x) (hx' : x ≤ 1.754)
    (hy : 1.15 ≤ y) (hy' : y ≤ 7 / 6) (ht : 0 ≤ τ) (ht' : τ ≤ 0.01441) :
    let p := -τ * (x - y) / x
    (-0.0051 ≤ p ∧ p ≤ 0.07) ∧ 2.28 * (x * p) ≤ 0.028 := by
  intro p
  have hx₀ : 0 < x := by linarith only [hx]
  have h₁ : x - y ≤ 0.345 * x := by linarith only [hy, hx']
  have h₂ : -τ * (x - y) ≤ 0.0087 := by
    have h : y - x ≤ 7 / 6 - 0.563 := by linarith only [hx, hy']
    linarith only [mul_le_mul_of_nonneg_left h ht, ht']
  unfold p
  rw [le_div_iff₀ hx₀, div_le_iff₀ hx₀, mul_div_cancel₀ _ hx₀.ne']
  refine ⟨⟨?_, by linarith only [h₂, hx]⟩, by linarith only [h₂]⟩
  linarith only [mul_le_mul_of_nonneg_left h₁ ht, mul_le_mul_of_nonneg_right ht' hx₀.le, hx₀]

private theorem g_fifteen_six {x p : Fin 7 → ℝ} (hx : Antitone x) (hs : ∑ i, x i = 7)
    (h₆ : 0.563 ≤ x 5) (hl : x (Fin.last 6) ≤ 0.10) {τ : ℝ} (ht : 0 ≤ τ)
    (hp : ∀ i : Fin 6, p i.castSucc = -τ * (x i.castSucc - (7 - x (Fin.last 6)) / 6) /
      x i.castSucc) :
    let v := spread x - (1 - x (Fin.last 6)) ^ 2 / 6
    let S := fun i : Fin 6 => x i.castSucc * p i.castSucc
    (∑ i, S i) = 0 ∧ (∑ i, S i ^ 2) = 7 * τ ^ 2 * v ∧
      (∑ i, x i.castSucc * S i) = -(7 * τ * v) := by
  intro v S
  let q : Fin 7 → ℝ := Fin.lastCases 0 (fun i => p i.castSucc)
  have hq (i : Fin 6) : q i.castSucc = p i.castSucc := by simp only [q, Fin.lastCases_castSucc]
  have hq₇ : q (Fin.last 6) = 0 := by simp only [q, Fin.lastCases_last]
  obtain ⟨hS, -, -, hX, hT, -⟩ := self_centered_moments hx hs
    (le_trans (by norm_num) h₆) (hl.trans (by norm_num)) ht
    (fun i => (hq i).trans (hp i)) hq₇ 1
  dsimp only at hS hX hT
  rw [Fin.sum_univ_castSucc] at hS hX hT
  simp only [hq, hq₇, zero_pow (by decide : 2 ≠ 0), mul_zero, add_zero, one_mul] at hS hX hT
  refine ⟨hS, ?_, ?_⟩
  · refine Eq.trans ?_ hT
    exact sum_congr rfl fun i _ => by unfold S; ring
  · simp only [sub_mul, one_mul, sum_sub_distrib, hS, zero_sub] at hX
    rw [mul_one] at hX
    exact neg_eq_iff_eq_neg.mp hX

/-- The trial for the diagonal and exterior product estimates of (G15). -/
theorem self_g_fifteen_trial {x : Fin 7 → ℝ} (hx : Antitone x) (hs : ∑ i, x i = 7)
    (hX : x 0 ≤ 1.754) (h₆ : 0.563 ≤ x 5) (hl : 0 ≤ x (Fin.last 6))
    (hl' : x (Fin.last 6) ≤ 0.10)
    (hv : spread x - (1 - x (Fin.last 6)) ^ 2 / 6 ≤ 0.059) :
    let ℓ := x (Fin.last 6)
    let y := (7 - ℓ) / 6
    let v := spread x - (1 - ℓ) ^ 2 / 6
    let ρ := 2.25 * 0.43 * (251 / 171 : ℝ)
    let τ := 3 * 0.30 / (110 * 0.4 * ρ)
    ∃ p : Fin 7 → ℝ, (∀ i, -0.0051 ≤ p i ∧ p i ≤ 0.07) ∧
      (∀ i : Fin 6, p i.castSucc = -τ * (x i.castSucc - y) / x i.castSucc) ∧
      p (Fin.last 6) = 0.07 ∧ (∑ i, x i * p i) = 0.07 * ℓ ∧
      (∑ i, x i * p i ^ 2) ≤ 0.00259 * v + 0.0049 * ℓ ∧
      (∑ i, x i * p i ^ 2) ≤ 0.000643 ∧
      (∑ i, (x i * p i) ^ 2) = 7 * τ ^ 2 * v + 0.0049 * ℓ ^ 2 ∧
      (∑ i, x i * (x i * p i)) = -(7 * τ * v) + 0.07 * ℓ ^ 2 ∧
      (∀ i, 2.28 * (x i * p i) ≤ 0.028) := by
  intro ℓ y v ρ τ
  have ht : 0 ≤ τ := by unfold τ ρ; norm_num
  have ht' : τ ≤ 0.01441 := by unfold τ ρ; norm_num
  have hy : 1.15 ≤ y := by unfold y ℓ; linarith only [hl']
  have hy' : y ≤ 7 / 6 := by unfold y ℓ; linarith only [hl]
  have hmin (i : Fin 6) : 0.563 ≤ x i.castSucc :=
    h₆.trans (hx (show i.castSucc ≤ (5 : Fin 7) from Nat.le_of_lt_succ i.isLt))
  let p : Fin 7 → ℝ := Fin.lastCases 0.07 fun i => -τ * (x i.castSucc - y) / x i.castSucc
  have hp (i : Fin 6) : p i.castSucc = -τ * (x i.castSucc - y) / x i.castSucc := by
    simp only [p, Fin.lastCases_castSucc]
  have hp₇ : p (Fin.last 6) = 0.07 := by simp only [p, Fin.lastCases_last]
  have hentry (i) : (-0.0051 ≤ p i ∧ p i ≤ 0.07) ∧ 2.28 * (x i * p i) ≤ 0.028 := by
    induction i using Fin.lastCases with
    | last =>
      rw [hp₇]
      exact ⟨by norm_num, by linarith only [hl']⟩
    | cast i =>
      rw [hp]
      exact g_fifteen_entry (hmin i) ((hx (Fin.zero_le _)).trans hX) hy hy' ht ht'
  obtain ⟨hS, hT, hY⟩ := g_fifteen_six (p := p) hx hs h₆ hl' ht hp
  have hv₀ : 0 ≤ v := by
    have he : ∑ i : Fin 6, (x i.castSucc - y) ^ 2 = 7 * v :=
      (self_ea_split hs (hl'.trans (by norm_num))).1
    have h : 0 ≤ 7 * v := he ▸ sum_nonneg fun _ _ => sq_nonneg _
    linarith only [h]
  have hcost : (∑ i, x i * p i ^ 2) ≤ 0.00259 * v + 0.0049 * ℓ := by
    have h₁ : 0.563 * (∑ i : Fin 6, x i.castSucc * p i.castSucc ^ 2) ≤ 7 * τ ^ 2 * v := by
      rw [mul_sum, ← hT]
      refine sum_le_sum fun i _ => ?_
      have hi : 0 ≤ x i.castSucc := le_trans (by norm_num) (hmin i)
      exact (mul_le_mul_of_nonneg_right (hmin i) (mul_nonneg hi (sq_nonneg _))).trans_eq
        (by ring)
    have h₂ : 7 * τ ^ 2 ≤ 0.563 * 0.00259 := by unfold τ ρ; norm_num
    rw [Fin.sum_univ_castSucc, hp₇]
    change _ + ℓ * 0.07 ^ 2 ≤ _
    linarith only [h₁, mul_le_mul_of_nonneg_right h₂ hv₀]
  refine ⟨p, fun i => (hentry i).1, hp, hp₇, ?_, hcost, ?_, ?_, ?_, fun i => (hentry i).2⟩
  · rw [Fin.sum_univ_castSucc, hp₇, hS, zero_add, mul_comm]
  · change v ≤ 0.059 at hv
    change ℓ ≤ 0.10 at hl'
    linarith only [hcost, hv, hl']
  · rw [Fin.sum_univ_castSucc, hp₇, hT]
    unfold v ℓ
    ring
  · rw [Fin.sum_univ_castSucc, hp₇, hY]
    unfold v ℓ
    ring

end HarmonicMap
