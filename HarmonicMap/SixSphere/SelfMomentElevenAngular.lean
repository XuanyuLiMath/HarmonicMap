module

public import Mathlib.Analysis.InnerProductSpace.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Removing the trace from the transverse multiplier

III.3E.6, `main.tex` lines 13487–13507. The squared norm of
the trace-free multiplier is five sixths of the transverse
coefficient, before the factor 1/6 from the normalized center.
-/

open Finset
open scoped RealInnerProductSpace

public section

namespace HarmonicMap

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

/-- Trace and trace-free components of the angular products on six rows. -/
theorem self_moment_eleven_angular (D : Fin 6 → Fin 6 → H) (Z : H) (K c : ℝ)
    (hD : ∀ i j, (∑ r, ⟪D i r, D j r⟫) = (if i = j then K else 0) ∧
      ⟪∑ r, D r r, D i j⟫ = if i = j then K else 0)
    (hZ : ∀ i j, ⟪Z, D i j⟫ = if i = j then c else 0) (q : Fin 6 → ℝ) :
    let A := ∑ r, D r r
    let B := fun r => (∑ i, q i • D i r) - (q r / 6) • A
    ‖A‖ ^ 2 = 6 * K ∧ ⟪Z, A⟫ = 6 * c ∧
      (∀ r, ⟪A, B r⟫ = 0 ∧ ⟪Z, B r⟫ = 0) ∧
      (∑ r, ‖B r‖ ^ 2) = 5 / 6 * K * ∑ i, q i ^ 2 := by
  intro A B
  let Y := fun r => ∑ i, q i • D i r
  have hA (i j) : ⟪A, D i j⟫ = if i = j then K else 0 := (hD i j).2
  have ha : ⟪A, A⟫ = 6 * K := by
    conv_lhs => rhs; unfold A
    simp [inner_sum, hA]
  have hz : ⟪Z, A⟫ = 6 * c := by simp [A, inner_sum, hZ]
  have hy (r) : ⟪A, Y r⟫ = q r * K := by
    simp only [Y, inner_sum, real_inner_smul_right, hA, mul_ite, mul_zero,
      sum_ite_eq', mem_univ, ite_true]
  have hy' (r) : ⟪Z, Y r⟫ = q r * c := by
    simp only [Y, inner_sum, real_inner_smul_right, hZ, mul_ite, mul_zero,
      sum_ite_eq', mem_univ, ite_true]
  have hn : ‖A‖ ^ 2 = 6 * K := by rw [← real_inner_self_eq_norm_sq, ha]
  refine ⟨hn, hz, fun r => ?_, ?_⟩
  · change ⟪A, Y r - (q r / 6) • A⟫ = 0 ∧ ⟪Z, Y r - (q r / 6) • A⟫ = 0
    simp only [inner_sub_right, real_inner_smul_right, ha, hz, hy, hy']
    constructor <;> ring
  · have hi (i j) : ∑ r, ⟪D i r, D j r⟫ = if i = j then K else 0 := (hD i j).1
    have hp (i) : ∑ r, ⟪D i r, Y r⟫ = q i * K := by
      simp only [Y, inner_sum, real_inner_smul_right]
      rw [sum_comm]
      simp only [← mul_sum, hi, mul_ite, mul_zero, sum_ite_eq, mem_univ, ite_true]
    have hY : ∑ r, ‖Y r‖ ^ 2 = K * ∑ i, q i ^ 2 := by
      simp only [← real_inner_self_eq_norm_sq]
      have he (r) : ⟪Y r, Y r⟫ = ∑ i, q i * ⟪D i r, Y r⟫ := by
        conv_lhs => lhs; unfold Y
        simp only [sum_inner, real_inner_smul_left]
      simp only [he]
      rw [sum_comm]
      simp only [← mul_sum, hp]
      rw [mul_sum]
      exact sum_congr rfl fun i _ => by ring
    have hb (r) : ‖B r‖ ^ 2 = ‖Y r‖ ^ 2 - K / 6 * q r ^ 2 := by
      change ‖Y r - (q r / 6) • A‖ ^ 2 = _
      rw [norm_sub_sq_real, norm_smul, mul_pow, Real.norm_eq_abs, sq_abs, hn,
        real_inner_smul_right, real_inner_comm A, hy]
      ring
    simp only [hb, sum_sub_distrib, ← mul_sum, hY]
    ring

end HarmonicMap
