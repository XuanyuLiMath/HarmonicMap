module

public import Mathlib.Analysis.Real.Sqrt
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# Diagonal quadratic multipliers on the angular sphere

III.2C.2, `main.tex` lines 11310–11334. Centering the slice fractions
removes the trace of the diagonal multiplier before Cauchy–Schwarz.
-/

open Finset

public section

namespace HarmonicMap

/-- The diagonal pairing is controlled by the squared deviations of the six slices. -/
theorem self_multiplier_diagonal (t ρ : Fin 6 → ℝ) (ht : ∑ k, t k = 0)
    (ht' : ∑ k, t k ^ 2 = 24) (hρ : ∑ k, ρ k = 1) (i : ℕ) :
    |∑ k, t k * ((1 + 2 * (i : ℝ) * ρ k) / (2 * (i : ℝ) + 6))| ≤
      (i : ℝ) / (i + 3) * Real.sqrt (24 * ((∑ k, ρ k ^ 2) - 1 / 6)) := by
  have hcenter : (∑ k, (ρ k - 1 / 6) ^ 2) = (∑ k, ρ k ^ 2) - 1 / 6 := by
    have he (k) : (ρ k - 1 / 6) ^ 2 = ρ k ^ 2 - ρ k * (1 / 3) + 1 / 36 := by ring
    simp only [he, sum_add_distrib, sum_sub_distrib, ← sum_mul, hρ, sum_const,
      card_univ, Fintype.card_fin, nsmul_eq_mul, Nat.cast_ofNat]
    ring
  have hcs := sum_mul_sq_le_sq_mul_sq univ t (fun k => ρ k - 1 / 6)
  rw [ht', hcenter] at hcs
  have he (k) : t k * ((1 + 2 * (i : ℝ) * ρ k) / (2 * (i : ℝ) + 6)) =
      t k * (1 / 6) + (i : ℝ) / (i + 3) * (t k * (ρ k - 1 / 6)) := by
    field_simp
    ring
  rw [sum_congr rfl fun k _ => he k, sum_add_distrib, ← sum_mul, ht, zero_mul, zero_add,
    ← mul_sum, abs_mul, abs_of_nonneg (show 0 ≤ (i : ℝ) / (i + 3) by positivity)]
  exact mul_le_mul_of_nonneg_left (Real.abs_le_sqrt hcs) (by positivity)

/-- If no slice exceeds three quarters, the sum of squared fractions is at most five eighths. -/
theorem self_multiplier_slices (ρ : Fin 6 → ℝ) (hρ : ∑ k, ρ k = 1) (h : ∀ k, 0 ≤ ρ k) :
    (∑ k, ρ k ^ 2) ≤ 1 ∧ ((∀ k, ρ k ≤ 0.75) → (∑ k, ρ k ^ 2) ≤ 0.625) := by
  refine ⟨?_, fun hcap => ?_⟩
  · simpa only [hρ, one_pow] using sum_sq_le_sq_sum_of_nonneg (s := univ) (fun k _ => h k)
  by_cases hsmall : ∀ k, ρ k ≤ 0.5
  · calc
      (∑ k, ρ k ^ 2) ≤ ∑ k, 0.5 * ρ k :=
        sum_le_sum fun k _ => by rw [sq]; exact mul_le_mul_of_nonneg_right (hsmall k) (h k)
      _ ≤ 0.625 := by rw [← mul_sum, hρ]; norm_num
  obtain ⟨k, hk⟩ := not_forall.mp hsmall
  have hc := sum_sq_le_sq_sum_of_nonneg (s := univ.erase k) (fun j _ => h j)
  have hs : ∑ j ∈ univ.erase k, ρ j = 1 - ρ k := by
    rw [eq_sub_iff_add_eq, sum_erase_add _ _ (mem_univ k), hρ]
  rw [hs] at hc
  rw [← sum_erase_add univ (fun j => ρ j ^ 2) (mem_univ k)]
  nlinarith only [hc, mul_nonneg (sub_nonneg.mpr (le_of_not_ge hk))
    (sub_nonneg.mpr (hcap k))]

end HarmonicMap
