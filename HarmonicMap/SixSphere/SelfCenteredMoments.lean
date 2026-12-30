module

public import HarmonicMap.SixSphere.SelfEASplit

/-!
# Moments of the six-axis centered correction

III.1.14, `main.tex` lines 7852–7868 and 7911–7926. The trial
vanishes on the last axis, which may have zero mass.
-/

public section

namespace HarmonicMap

/-- The signed, positive, negative and squared sums needed for (J4).
The first six axes use `Fin.castSucc`, in the same order as in (EA). -/
theorem self_centered_moments {x p : Fin 7 → ℝ} (hx : Antitone x) (hs : ∑ i, x i = 7)
    (h₆ : 0.45 ≤ x 5) (hl : x (Fin.last 6) ≤ 0.20) {τ : ℝ} (hτ : 0 ≤ τ)
    (hp : ∀ i : Fin 6, p i.castSucc = -τ * (x i.castSucc - (7 - x (Fin.last 6)) / 6) /
      x i.castSucc) (hp₇ : p (Fin.last 6) = 0) (s : ℝ) :
    let l := x (Fin.last 6)
    let y := (7 - l) / 6
    let v := spread x - (1 - l) ^ 2 / 6
    let r := fun i : Fin 6 => x i.castSucc - y
    let L := ∑ i, max (r i) 0
    let B := ∑ i, max (r i) 0 ^ 2
    let S := fun i => x i * p i
    let N := fun i => max (-S i) 0
    (∑ i, S i) = 0 ∧
    (∑ i, max (S i) 0) = τ * L ∧ (∑ i, N i) = τ * L ∧
    (∑ i, (1 - s * x i) * S i) = 7 * s * τ * v ∧
    (∑ i, x i * (x i * p i ^ 2)) = 7 * τ ^ 2 * v ∧
    (∑ i, N i * (x i - 1)) = τ * (B + (y - 1) * L) := by
  intro l y v r L B S N
  have hr : ∑ i, r i = 0 := by
    rw [Fin.sum_univ_castSucc] at hs
    unfold r y l
    rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      nsmul_eq_mul, Nat.cast_ofNat]
    linarith only [hs]
  have hv : ∑ i, r i ^ 2 = 7 * v := (self_ea_split hs (hl.trans (by norm_num))).1
  have hS (i : Fin 6) : S i.castSucc = -τ * r i := by
    have hi : i.castSucc ≤ (5 : Fin 7) := Nat.le_of_lt_succ i.isLt
    have hx0 : 0 < x i.castSucc := lt_of_lt_of_le (by norm_num) (h₆.trans (hx hi))
    unfold S
    rw [hp, mul_div_cancel₀ _ hx0.ne']
  have hS₇ : S (Fin.last 6) = 0 := by simp only [S, hp₇, mul_zero]
  have hN₇ : N (Fin.last 6) = 0 := by simp only [N, hS₇, neg_zero, max_self]
  have hN (i : Fin 6) : N i.castSucc = τ * max (r i) 0 := by
    unfold N
    rw [hS, neg_mul, neg_neg, mul_max_of_nonneg _ _ hτ, mul_zero]
  have hsum : ∑ i, S i = 0 := by
    rw [Fin.sum_univ_castSucc, hS₇]
    simp only [hS, ← Finset.mul_sum, hr, mul_zero, add_zero]
  have hn : ∑ i, N i = τ * L := by
    rw [Fin.sum_univ_castSucc, hN₇, add_zero]
    simp only [hN, ← Finset.mul_sum, L]
  refine ⟨hsum, ?_, hn, ?_, ?_, ?_⟩
  · have he (i : Fin 7) : max (S i) 0 = S i + N i := by
      unfold N
      rcases le_total 0 (S i) with h | h
      · rw [max_eq_left h, max_eq_right (neg_nonpos.mpr h), add_zero]
      · rw [max_eq_right h, max_eq_left (neg_nonneg.mpr h), add_neg_cancel]
    simp only [he, Finset.sum_add_distrib, hsum, hn, zero_add]
  · have he (i : Fin 6) : (1 - s * x i.castSucc) * S i.castSucc =
        (s * τ) * r i ^ 2 + ((s * y - 1) * τ) * r i := by
      rw [hS]
      unfold r
      ring
    rw [Fin.sum_univ_castSucc, hS₇, mul_zero, add_zero]
    simp only [he, Finset.sum_add_distrib, ← Finset.mul_sum, hv, hr]
    ring
  · have he (i : Fin 6) : x i.castSucc * (x i.castSucc * p i.castSucc ^ 2) =
        τ ^ 2 * r i ^ 2 := by
      rw [← mul_assoc, ← sq, ← mul_pow, show x i.castSucc * p i.castSucc = _ from hS i,
        mul_pow, neg_sq]
    rw [Fin.sum_univ_castSucc, hp₇]
    simp only [he, ← Finset.mul_sum, hv]
    ring
  · have he (i : Fin 6) : N i.castSucc * (x i.castSucc - 1) =
        τ * (max (r i) 0 ^ 2 + (y - 1) * max (r i) 0) := by
      rw [hN]
      rcases le_total 0 (r i) with h | h
      · rw [max_eq_left h]
        unfold r
        ring
      · rw [max_eq_right h]
        ring
    rw [Fin.sum_univ_castSucc, hN₇, zero_mul, add_zero]
    simp only [he, ← Finset.mul_sum, Finset.sum_add_distrib, B, L]

end HarmonicMap
