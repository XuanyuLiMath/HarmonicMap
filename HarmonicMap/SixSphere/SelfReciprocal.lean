module

public import HarmonicMap.Defs.SixSphere
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

/-!
# Reciprocal comparison for the six remaining axes

III.1.10, `main.tex` lines 6932–6950. The centered second moment bounds
each deviation from `v`. A tangent to the square at `c` then gives a
common positive lower bound `u` for the shifted axes. The polynomial
majorant of the reciprocal uses only these two moments.
-/

public section

namespace HarmonicMap

private theorem reciprocal_majorant {y u v : ℝ} (hu : 0 < u) (hy : u ≤ y) :
    u * v ^ 2 * (1 / y) ≤ y ^ 2 - (2 * v + u) * y + (v ^ 2 + 2 * u * v) := by
  rw [← mul_div_assoc, mul_one, div_le_iff₀ (hu.trans_le hy)]
  linarith only [mul_nonneg (sub_nonneg.mpr hy) (sq_nonneg (y - v))]

/-- A sufficient two-moment test for the reciprocal sum in (TH). -/
theorem self_reciprocal_bound {x : Fin 7 → ℝ} {τ D u v c : ℝ}
    (hsum : ∑ i, x i = 7) (hd : spread x ≤ D) (hp : x 6 < τ)
    (hu : 0 < u) (hv : 0 < v) (hc : c < v) :
    let p := τ - x 6
    let S := 7 * (1 - τ) + p
    let A := 7 * (D + (1 - τ) ^ 2) - p ^ 2
    2 * (v - c) * u ≤ v ^ 2 - c ^ 2 - A + 2 * v * S - 6 * v ^ 2 →
    p * (A - (2 * v + u) * S + 6 * (v ^ 2 + 2 * u * v)) ≤ u * v ^ 2 →
    (∀ i ∈ (Finset.univ : Finset (Fin 7)).erase 6, τ < x i) ∧
      (τ - x 6) * (∑ i ∈ (Finset.univ : Finset (Fin 7)).erase 6, 1 / (x i - τ)) ≤ 1 := by
  intro p S A h₁ h₂
  let I := (Finset.univ : Finset (Fin 7)).erase 6
  let y := fun i => x i - τ
  have hI : (I.card : ℝ) = 6 := by
    unfold I
    rw [Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ, Fintype.card_fin]
    norm_num
  have hS : ∑ i ∈ I, y i = S := by
    have h : ∑ i, y i = 7 * (1 - τ) := by
      simp only [y, Finset.sum_sub_distrib, hsum, Finset.sum_const, Finset.card_univ,
        Fintype.card_fin, nsmul_eq_mul]
      push_cast
      ring
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ 6)] at h
    change x 6 - τ + (∑ i ∈ I, y i) = _ at h
    unfold S p
    linarith only [h]
  have hA : ∑ i ∈ I, y i ^ 2 ≤ A := by
    have he (i : Fin 7) : y i ^ 2 =
        (x i - 1) ^ 2 + 2 * (1 - τ) * (x i - 1) + (1 - τ) ^ 2 := by unfold y; ring
    have h : ∑ i, y i ^ 2 ≤ 7 * (D + (1 - τ) ^ 2) := by
      have hz : ∑ i, (x i - 1) = 0 := by
        rw [Finset.sum_sub_distrib, hsum]
        norm_num
      simp only [he, Finset.sum_add_distrib, ← Finset.mul_sum, hz, Finset.sum_const,
        Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      push_cast
      unfold spread at hd
      linarith only [hd]
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ 6)] at h
    change (x 6 - τ) ^ 2 + (∑ i ∈ I, y i ^ 2) ≤ _ at h
    unfold A p
    linarith only [h]
  have hy (i) (hi : i ∈ I) : u ≤ y i := by
    have h := Finset.single_le_sum (f := fun j => (y j - v) ^ 2)
      (fun j _ => sq_nonneg _) hi
    have he (j) : (y j - v) ^ 2 = y j ^ 2 - 2 * v * y j + v ^ 2 := by ring
    simp only [he, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum,
      hS, Finset.sum_const, nsmul_eq_mul, hI] at h
    apply le_of_mul_le_mul_left _ (show 0 < 2 * (v - c) by linarith only [hc])
    linarith only [h₁, h, hA, sq_nonneg (y i - c)]
  refine ⟨fun i hi => sub_pos.mp (hu.trans_le (hy i hi)), ?_⟩
  have hm := Finset.sum_le_sum (s := I) fun i hi => reciprocal_majorant (v := v) hu (hy i hi)
  rw [← Finset.mul_sum, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum,
    hS, Finset.sum_const, nsmul_eq_mul, hI] at hm
  have hb : u * v ^ 2 * (∑ i ∈ I, 1 / y i) ≤ A - (2 * v + u) * S +
      6 * (v ^ 2 + 2 * u * v) := by linarith only [hm, hA]
  have hf := (mul_le_mul_of_nonneg_left hb (sub_pos.mpr hp).le).trans h₂
  apply le_of_mul_le_mul_left _ (show 0 < u * v ^ 2 by positivity)
  change u * v ^ 2 * (p * ∑ i ∈ I, 1 / y i) ≤ u * v ^ 2 * 1
  linarith only [hf]

end HarmonicMap
