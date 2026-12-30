module

public import HarmonicMap.SixSphere.SelfREEta
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Squared estimates for the six diagonal entries

III.3D.1, `main.tex` lines 12942–12993. Work directly with the
six real coordinates. Subtracting their average lowers the squared
norm even when an arbitrary constant has already been removed.
-/

open Finset

public section

namespace HarmonicMap

/-- Pair two diagonal arrays with prescribed upper bounds on their norms. -/
theorem self_fi_pair (f g : Fin 6 → ℝ) {A B : ℝ} (ha : 0 ≤ A) (hb : 0 ≤ B)
    (hf : ∑ i, f i ^ 2 ≤ A ^ 2) (hg : ∑ i, g i ^ 2 ≤ B ^ 2) :
    ∑ i, f i * g i ≤ A * B := by
  refine le_of_sq_le_sq ?_ (mul_nonneg ha hb)
  rw [mul_pow]
  exact (sum_mul_sq_le_sq_mul_sq univ f g).trans
    (mul_le_mul hf hg (sum_nonneg fun _ _ => sq_nonneg _) (sq_nonneg _))

/-- Combine two bounds before projecting away the trace. -/
theorem self_fi_add (f g : Fin 6 → ℝ) {A B : ℝ} (ha : 0 ≤ A) (hb : 0 ≤ B)
    (hf : ∑ i, f i ^ 2 ≤ A ^ 2) (hg : ∑ i, g i ^ 2 ≤ B ^ 2) :
    ∑ i, (f i + g i) ^ 2 ≤ (A + B) ^ 2 := by
  have hp := self_fi_pair f g ha hb hf hg
  have he (i) : (f i + g i) ^ 2 = f i ^ 2 + 2 * (f i * g i) + g i ^ 2 := by ring
  simp only [he, sum_add_distrib, ← mul_sum]
  linarith only [hf, hg, hp]

/-- A diagonal coefficient bounded uniformly in absolute value. -/
theorem self_fi_mul (f g : Fin 6 → ℝ) {A B : ℝ}
    (hf : ∀ i, |f i| ≤ A) (hg : ∑ i, g i ^ 2 ≤ B ^ 2) :
    ∑ i, (f i * g i) ^ 2 ≤ (A * B) ^ 2 := by
  rw [mul_pow]
  refine le_trans ?_ (mul_le_mul_of_nonneg_left hg (sq_nonneg _))
  rw [mul_sum]
  refine sum_le_sum fun i _ => ?_
  rw [mul_pow]
  exact mul_le_mul_of_nonneg_right (sq_le_sq.mpr ((hf i).trans (le_abs_self _))) (sq_nonneg _)

/-- Remove the trace after discarding any constant term in the array. -/
theorem self_fi_center (f g : Fin 6 → ℝ) (c d : ℝ) (hf : ∀ i, f i = c * g i + d) :
    (∑ i, (f i - (∑ j, f j) / 6) ^ 2) ≤ c ^ 2 * ∑ i, g i ^ 2 := by
  let S := ∑ i, g i
  have he (i) : f i - (∑ j, f j) / 6 = c * (g i - S / 6) := by
    simp only [hf, sum_add_distrib, ← mul_sum, sum_const, card_univ, Fintype.card_fin,
      nsmul_eq_mul, Nat.cast_ofNat]
    unfold S
    ring
  simp only [he, mul_pow, ← mul_sum]
  refine mul_le_mul_of_nonneg_left ?_ (sq_nonneg _)
  have hh (i) : (g i - S / 6) ^ 2 = g i ^ 2 - S / 3 * g i + S ^ 2 / 36 := by ring
  simp only [hh, sum_sub_distrib, sum_add_distrib, ← mul_sum, sum_const, card_univ,
    Fintype.card_fin, nsmul_eq_mul, Nat.cast_ofNat]
  unfold S
  linarith only [sq_nonneg (∑ i, g i)]

end HarmonicMap
