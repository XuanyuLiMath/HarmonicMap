module

public import Mathlib.Basic.Real.Basic
public import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import HarmonicMap.SixSphere.SelfG19Block
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Weighted second moment in the trace estimate

III.3D.1, `main.tex` lines 12915–12946. Center both factors before
applying Cauchy–Schwarz. The fourth-moment bound controls the
variance of the squared deviations even when the spread vanishes.
-/

open Finset

public section

namespace HarmonicMap

/-- Two-sided bound for the weighted sum of squared strong-axis deviations. -/
theorem self_fi_trace_moment (a δ : Fin 6 → ℝ) {v : ℝ} (hδ : ∑ i, δ i = 0)
    (hv : ∑ i, δ i ^ 2 = 7 * v) (hn : ∑ i, (a i - (∑ j, a j) / 6) ^ 2 ≤ 0.1255) :
    let A := (∑ i, a i) / 6
    let R := ∑ i, a i * δ i ^ 2
    (A - 0.265) * (7 * v) ≤ R ∧ R ≤ (A + 0.265) * (7 * v) := by
  intro A R
  let S := ∑ i, δ i ^ 2
  let t := fun i => a i - A
  let c := fun i => δ i ^ 2 - S / 6
  have ht : ∑ i, t i = 0 := by
    simp only [t, A, sum_sub_distrib, sum_const, card_univ, Fintype.card_fin,
      nsmul_eq_mul, Nat.cast_ofNat]
    ring
  have he : ∑ i, t i * c i = R - A * S := by
    simp only [c, mul_sub, sum_sub_distrib, ← sum_mul, ht, zero_mul, sub_zero]
    simp only [t, sub_mul, sum_sub_distrib, ← mul_sum, R, S]
  have hc : ∑ i, c i ^ 2 ≤ 5 / 9 * S ^ 2 := self_g_nineteen_fourth hδ
  have hcs := (sum_mul_sq_le_sq_mul_sq univ t c).trans
    (mul_le_mul hn hc (sum_nonneg fun _ _ => sq_nonneg _) (by norm_num))
  have hS : 0 ≤ S := sum_nonneg fun _ _ => sq_nonneg _
  have h : |∑ i, t i * c i| ≤ 0.265 * S := by
    apply le_of_sq_le_sq _ (by positivity)
    rw [sq_abs]
    linarith only [hcs, sq_nonneg S]
  rw [he, abs_le] at h
  change S = 7 * v at hv
  rw [← hv]
  constructor <;> linarith only [h.1, h.2]

end HarmonicMap
