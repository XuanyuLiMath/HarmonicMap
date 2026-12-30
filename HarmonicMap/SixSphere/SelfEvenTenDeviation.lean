module

public import Mathlib.Analysis.Real.Sqrt
import HarmonicMap.SixSphere.SelfG19Block
import Mathlib.Algebra.Order.Chebyshev
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity

/-!
# Strong diagonal and pair deviations in (RE10)

III.3C.4, `main.tex` lines 12653–12715. Center the squares before
applying Cauchy–Schwarz to a trace-free diagonal. For two distinct
axes the remaining four deviations sum to the negative of the pair sum.
-/

open Finset

public section

namespace HarmonicMap

private theorem even_ten_centered_sq {p d : Fin 6 → ℝ}
    (hp : ∑ i, p i = 0) (hd : ∑ i, d i = 0) :
    (∑ i, p i * d i ^ 2) ^ 2 ≤ (∑ i, p i ^ 2) * (5 / 9 * (∑ i, d i ^ 2) ^ 2) := by
  let S := ∑ i, d i ^ 2
  let c := fun i => d i ^ 2 - S / 6
  have he : ∑ i, p i * c i = ∑ i, p i * d i ^ 2 := by
    simp only [c, mul_sub, sum_sub_distrib, ← sum_mul, hp, zero_mul, sub_zero]
  rw [← he]
  exact (sum_mul_sq_le_sq_mul_sq univ p c).trans
    (mul_le_mul_of_nonneg_left (self_g_nineteen_fourth hd) (sum_nonneg fun _ _ => sq_nonneg _))

/-- Bounds on both mixed moments, homogeneous in the strong diagonal and spread. -/
theorem self_even_ten_deviation {δ d : Fin 6 → ℝ} {m : ℝ} (hm : 0 ≤ m)
    (hδ : ∑ i, δ i = 0) (h₂ : ∑ i, δ i ^ 2 = 7 * m ^ 2) (hd : ∑ i, d i = 0) :
    |∑ i, δ i * d i ^ 2| ≤ 0.48 * (m / 0.243) * (∑ i, d i ^ 2) ∧
    |∑ i, δ i ^ 2 * d i| ≤ Real.sqrt (5 / 9) * (7 * m ^ 2) * Real.sqrt (∑ i, d i ^ 2) := by
  have hS : 0 ≤ ∑ i, d i ^ 2 := sum_nonneg fun _ _ => sq_nonneg _
  constructor
  · have hc := even_ten_centered_sq hδ hd
    rw [h₂] at hc
    apply le_of_sq_le_sq _ (by positivity)
    rw [sq_abs, show m / 0.243 = m * 1000 / 243 by
      rw [show (0.243 : ℝ) = 243 / 1000 by norm_num, div_div_eq_mul_div]]
    linarith only [hc, sq_nonneg (m * ∑ i, d i ^ 2)]
  · have hc := even_ten_centered_sq hd hδ
    rw [h₂] at hc
    apply le_of_sq_le_sq _ (by positivity)
    rw [sq_abs, mul_pow, mul_pow, Real.sq_sqrt hS, Real.sq_sqrt (by norm_num)]
    simp_rw [show ∀ i, δ i ^ 2 * d i = d i * δ i ^ 2 from fun i => mul_comm _ _]
    linarith only [hc]

/-- Mean and mean square bounds on distinct strong axes. -/
theorem self_even_ten_deviation_pair {δ : Fin 6 → ℝ} {m : ℝ} (hm : 0 ≤ m)
    (hδ : ∑ i, δ i = 0) (h₂ : ∑ i, δ i ^ 2 = 7 * m ^ 2) {i j : Fin 6} (hij : i ≠ j) :
    -0.372 * (m / 0.243) ≤ (δ i + δ j) / 2 ∧
    (δ i ^ 2 + δ j ^ 2) / 2 ≤ 7 / 2 * m ^ 2 := by
  have hj : j ∈ univ.erase i := mem_erase.mpr ⟨hij.symm, mem_univ j⟩
  have hc := sq_sum_le_card_mul_sum_sq (s := (univ.erase i).erase j) (f := δ)
  rw [card_erase_of_mem hj, card_erase_of_mem (mem_univ i), card_univ, Fintype.card_fin,
    sum_erase_eq_sub hj, sum_erase_eq_sub (mem_univ i), hδ,
    sum_erase_eq_sub hj, sum_erase_eq_sub (mem_univ i), h₂] at hc
  norm_num at hc
  constructor
  · have h : -((δ i + δ j) / 2) ≤ 0.372 * (m / 0.243) := by
      apply le_of_sq_le_sq _ (by positivity)
      rw [show m / 0.243 = m * 1000 / 243 by
        rw [show (0.243 : ℝ) = 243 / 1000 by norm_num, div_div_eq_mul_div]]
      linarith only [hc, sq_nonneg (δ i - δ j), sq_nonneg m]
    linarith only [h]
  · linarith only [hc, sq_nonneg (δ i + δ j)]

end HarmonicMap
