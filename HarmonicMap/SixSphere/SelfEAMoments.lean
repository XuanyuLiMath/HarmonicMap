module

public import HarmonicMap.SixSphere.SelfFourthMoment
import Mathlib.Algebra.Order.Chebyshev
import Mathlib.Algebra.BigOperators.Field
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Moment comparison for the pair average

III.1.11, `main.tex` lines 7200–7254. Interpolate the cubic and reciprocal
at the comparison axes ℓ and y, with multiplicity two at y. The fourth
power estimate bounds the first moment of the common remainder weights.
-/

open Finset

public section

namespace HarmonicMap

private theorem ea_lower {n : ℕ} (hn : 3 ≤ n) {x : Fin n → ℝ}
    (hs : ∑ i, x i = (n : ℝ)) {t : ℝ} (ht : 0 < t)
    (hv : ∑ i, (x i - 1) ^ 2 = (n : ℝ) * t ^ 2 / ((n : ℝ) - 1)) (i : Fin n) :
    1 - t ≤ x i := by
  have hn' : (3 : ℝ) ≤ n := by exact_mod_cast hn
  have h0 : ∑ j, (x j - 1) = 0 := by simp [sum_sub_distrib, hs]
  have h1 : ∑ j ∈ univ.erase i, (x j - 1) = -(x i - 1) := by
    exact eq_neg_of_add_eq_zero_left ((sum_erase_add univ _ (mem_univ i)).trans h0)
  have h2 : ∑ j ∈ univ.erase i, (x j - 1) ^ 2 =
      (n : ℝ) * t ^ 2 / ((n : ℝ) - 1) - (x i - 1) ^ 2 :=
    eq_sub_of_add_eq ((sum_erase_add univ _ (mem_univ i)).trans hv)
  have h := sq_sum_le_card_mul_sum_sq (s := univ.erase i) (f := fun j => x j - 1)
  rw [h1, h2, neg_sq, card_erase_of_mem (mem_univ i), card_univ, Fintype.card_fin,
    Nat.cast_sub (by omega : 1 ≤ n), Nat.cast_one, mul_sub,
    mul_div_cancel₀ _ (by linarith only [hn'] : (n : ℝ) - 1 ≠ 0)] at h
  have hs2 : (x i - 1) ^ 2 ≤ t ^ 2 := by
    apply le_of_mul_le_mul_left _ (by linarith only [hn'] : 0 < (n : ℝ))
    linarith only [h]
  linarith only [(sq_le_sq.mp hs2).trans_eq (abs_of_pos ht), neg_le_abs (x i - 1)]

private theorem ea_fourth {n : ℕ} (hn : 3 ≤ n) {x : Fin n → ℝ}
    (hs : ∑ i, x i = (n : ℝ)) {t : ℝ} (ht : 0 < t)
    (hv : ∑ i, (x i - 1) ^ 2 = (n : ℝ) * t ^ 2 / ((n : ℝ) - 1)) :
    ∑ i, (x i - 1) ^ 4 ≤ (1 - t - 1) ^ 4 +
      ((n : ℝ) - 1) * (1 + t / ((n : ℝ) - 1) - 1) ^ 4 := by
  have hn' : (3 : ℝ) ≤ n := by exact_mod_cast hn
  have hr : 0 < (n : ℝ) - 1 := by linarith only [hn']
  have h0 : ∑ j, (x j - 1) = 0 := by simp [sum_sub_distrib, hs]
  let z := fun i => (x i - 1) / t
  have hz : ∑ i, z i = 0 := by unfold z; rw [← Finset.sum_div, h0, zero_div]
  have hz2 : ∑ i, z i ^ 2 = (n : ℝ) / ((n : ℝ) - 1) := by
    simp only [z, div_pow, ← Finset.sum_div, hv]
    field_simp
  have h := self_fourth_power hn hz hz2
  simp only [z, div_pow, ← Finset.sum_div] at h
  refine ((div_le_iff₀ (by positivity : 0 < t ^ 4)).mp h).trans_eq ?_
  field_simp
  ring

private theorem ea_axis_product {r t : ℝ} (hr : 2 ≤ r) (ht : 0 < t) (ht' : t < 1) :
    let y := 1 + t / r
    let l := 1 - t
    let c := 4 - l - 2 * y
    0 < c ∧ c * (l * y ^ 2) * (1 / l + r / y) ≤ l ^ 3 + r * y ^ 3 := by
  intro y l c
  have hr0 : 0 < r := by linarith only [hr]
  have hl : 0 < l := sub_pos.mpr ht'
  have hy : 0 < y := by unfold y; positivity
  have hc : 0 < c := by
    unfold c l y
    linarith only [(div_le_iff₀ hr0).mpr (show t ≤ t / 2 * r by
      linarith only [mul_le_mul_of_nonneg_left hr ht.le])]
  have hbrace : 0 ≤ r ^ 2 + 3 - 2 * (r - 1) * t / r := by
    rw [sub_nonneg, div_le_iff₀ hr0]
    linarith only [hr, pow_nonneg hr0.le 3,
      mul_le_mul_of_nonneg_left ht'.le (show 0 ≤ r - 1 by linarith only [hr])]
  have he : l ^ 3 + r * y ^ 3 - c * (l * y ^ 2) * (1 / l + r / y) =
      (r + 1) * t ^ 2 / r ^ 2 * (r ^ 2 + 3 - 2 * (r - 1) * t / r) := by
    rw [mul_assoc c, mul_add (l * y ^ 2),
      show l * y ^ 2 * (1 / l) = y ^ 2 by field_simp,
      show l * y ^ 2 * (r / y) = r * l * y by field_simp]
    unfold c l y
    field_simp
    ring
  refine ⟨hc, sub_nonneg.mp ?_⟩
  rw [he]
  exact mul_nonneg (by positivity) hbrace

private theorem ea_product {P I P₀ I₀ A : ℝ} (hA : 0 < A) (hI : 0 ≤ I₀)
    (hm : A * I₀ ≤ P₀) (hl : P₀ ≤ P) (hh : P - P₀ ≤ A * (I₀ - I)) :
    P * I ≤ P₀ * I₀ := by
  have hd := nonneg_of_mul_nonneg_right ((sub_nonneg.mpr hl).trans hh) hA
  linarith only [mul_le_mul_of_nonneg_right hh hI, mul_le_mul_of_nonneg_right (hm.trans hl) hd]

private theorem ea_interpolate {n : ℕ} {x : Fin n → ℝ} {l y r : ℝ}
    (hr : 0 < r) (hl : 0 < l) (hy : 0 < y) (hx : ∀ i, l ≤ x i)
    (hn : (n : ℝ) = 1 + r) (hs : ∑ i, x i = l + r * y)
    (hs2 : ∑ i, x i ^ 2 = l ^ 2 + r * y ^ 2)
    (hs4 : ∑ i, (x i - 1) ^ 4 ≤ (l - 1) ^ 4 + r * (y - 1) ^ 4)
    (hc : 0 < 4 - l - 2 * y)
    (hm : (4 - l - 2 * y) * (l * y ^ 2) * (1 / l + r / y) ≤ l ^ 3 + r * y ^ 3) :
    (∑ i, x i ^ 3) * (∑ i, 1 / x i) ≤ (l ^ 3 + r * y ^ 3) * (1 / l + r / y) := by
  let c := 4 - l - 2 * y
  let S := fun z : ℝ => (z - l) * (z - y) ^ 2
  have h0 : S l = 0 := by simp [S]
  have h1 : S y = 0 := by simp [S]
  have hs0 (i) : 0 ≤ S (x i) := mul_nonneg (sub_nonneg.mpr (hx i)) (sq_nonneg _)
  have hx0 (i) := hl.trans_le (hx i)
  have quad (a b d : ℝ) : ∑ i, (a * x i ^ 2 + b * x i + d) =
      a * l ^ 2 + b * l + d + r * (a * y ^ 2 + b * y + d) := by
    rw [sum_add_distrib, sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum, hs2, hs,
      sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul, hn]
    ring
  have hP : (∑ i, x i ^ 3) - (l ^ 3 + r * y ^ 3) = ∑ i, S (x i) := by
    have he (z : ℝ) : z ^ 3 - S z =
        (l + 2 * y) * z ^ 2 + (-(2 * l * y + y ^ 2)) * z + l * y ^ 2 := by
      unfold S
      ring
    have h := Finset.sum_congr (show (univ : Finset (Fin n)) = univ from rfl) fun i _ => he (x i)
    rw [sum_sub_distrib, quad, ← he l, ← he y] at h
    rw [h0, h1] at h
    linarith only [h]
  have hI : (∑ i, S (x i) / x i) = l * y ^ 2 * (1 / l + r / y - ∑ i, 1 / x i) := by
    have he (z : ℝ) (hz : 0 < z) : S z / z + l * y ^ 2 * (1 / z) =
        1 * z ^ 2 + (-(l + 2 * y)) * z + (y ^ 2 + 2 * l * y) := by
      unfold S
      field_simp
      ring
    have h := Finset.sum_congr (show (univ : Finset (Fin n)) = univ from rfl)
      fun i _ => he (x i) (hx0 i)
    rw [sum_add_distrib, ← Finset.mul_sum, quad, ← he l hl, ← he y hy] at h
    rw [h0, h1, zero_div, zero_div] at h
    rw [show r / y = r * (1 / y) by ring]
    linarith only [h]
  have hF : ∑ i, (x i - c) * S (x i) ≤ 0 := by
    have he (z : ℝ) : (z - c) * S z - (z - 1) ^ 4 =
        (l * c + 2 * (l + c) * y + y ^ 2 - 6) * z ^ 2 +
        (4 - 2 * l * c * y - (l + c) * y ^ 2) * z + (c * l * y ^ 2 - 1) := by
      unfold S c
      ring
    have h := Finset.sum_congr (show (univ : Finset (Fin n)) = univ from rfl) fun i _ => he (x i)
    rw [sum_sub_distrib, quad, ← he l, ← he y] at h
    rw [h0, h1, mul_zero, mul_zero] at h
    linarith only [h, hs4]
  have hge : l ^ 3 + r * y ^ 3 ≤ ∑ i, x i ^ 3 := by
    rw [← sub_nonneg, hP]
    exact Finset.sum_nonneg fun i _ => hs0 i
  have ha : 0 < c * (l * y ^ 2) := mul_pos hc (mul_pos hl (pow_pos hy 2))
  refine ea_product ha (by positivity) hm hge ?_
  rw [hP, mul_assoc c, ← hI]
  apply le_of_mul_le_mul_left _ (show 0 < c from hc)
  have ht : c * (∑ i, S (x i)) ≤ c * (c * ∑ i, S (x i) / x i) +
      ∑ i, (x i - c) * S (x i) := by
    simp only [Finset.mul_sum, ← Finset.sum_add_distrib]
    apply Finset.sum_le_sum
    intro i _
    have hi := hx0 i
    field_simp
    linarith only [mul_nonneg (sq_nonneg (x i - c)) (hs0 i)]
  exact ht.trans (add_le_of_nonpos_right hF)

/-- The product estimate in **(EA)** for the third and inverse moments.
The first two moments alone force each axis to be at least 1 − t. -/
theorem self_ea_moments {n : ℕ} (hn : 3 ≤ n) {x : Fin n → ℝ}
    (hs : ∑ i, x i = (n : ℝ)) {t : ℝ} (ht : 0 < t) (ht' : t < 1)
    (hv : ∑ i, (x i - 1) ^ 2 = (n : ℝ) * t ^ 2 / ((n : ℝ) - 1)) :
    let r := (n : ℝ) - 1
    let y := 1 + t / r
    let l := 1 - t
    (∀ i, l ≤ x i) ∧
      (∑ i, x i ^ 3) * (∑ i, 1 / x i) ≤ (l ^ 3 + r * y ^ 3) * (1 / l + r / y) := by
  intro r y l
  have hn' : (3 : ℝ) ≤ n := by exact_mod_cast hn
  have hr : 2 ≤ r := by unfold r; linarith only [hn']
  have hr0 : 0 < r := by linarith only [hr]
  have hn0 : (n : ℝ) = 1 + r := by unfold r; ring
  have hx : ∀ i, l ≤ x i := ea_lower hn hs ht hv
  have hs1 : (∑ i, x i) = l + r * y := by
    rw [hs, hn0]
    unfold y l
    field_simp
    ring
  have hs2 : (∑ i, x i ^ 2) = l ^ 2 + r * y ^ 2 := by
    have he (i) : (x i - 1) ^ 2 = x i ^ 2 - 2 * x i + 1 := by ring
    change ∑ i, (x i - 1) ^ 2 = (n : ℝ) * t ^ 2 / r at hv
    simp only [he, sum_add_distrib, sum_sub_distrib, ← Finset.mul_sum, hs, sum_const,
      card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one] at hv
    have hh : l ^ 2 + r * y ^ 2 = (n : ℝ) * t ^ 2 / r + (n : ℝ) := by
      rw [hn0]
      unfold l y
      field_simp
      ring
    linarith only [hv, hh]
  obtain ⟨hc, hm⟩ := ea_axis_product hr ht ht'
  exact ⟨hx, ea_interpolate hr0 (sub_pos.mpr ht') (by unfold y; positivity) hx hn0 hs1 hs2
    (ea_fourth hn hs ht hv) hc hm⟩

end HarmonicMap
