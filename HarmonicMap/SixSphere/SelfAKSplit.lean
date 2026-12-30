module

public import HarmonicMap.SixSphere.SelfAKEntries
public import HarmonicMap.SixSphere.SelfAKSymmetric
public import HarmonicMap.SixSphere.SelfAKFirst
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# The diagonal and off-diagonal parts of the strong form

III.5A.2–3 of `main.tex`. In the singular frame, both multipliers are diagonal.
Only the diagonal of the symmetric component couples to the scalar trace.
-/

open Finset Matrix
open scoped Matrix.Norms.Frobenius

public section

namespace HarmonicMap

local notation "𝕄" => Matrix (Fin 6) (Fin 6) ℝ

/-- The Frobenius trace pairing with a diagonal matrix uses only the diagonal. -/
theorem self_ak_diag_pair (A : 𝕄) (d : Fin 6 → ℝ) :
    (A * (diagonal d)ᵀ).trace = ∑ i, A i i * d i := by
  rw [diagonal_transpose, Matrix.trace]
  simp only [diag_apply, mul_diagonal]

/-- The diagonal and off-diagonal contributions to all four matrix pairings. -/
theorem self_ak_split (S N : 𝕄) (hs : Sᵀ = S) (hs₀ : S.trace = 0) (hn : Nᵀ = -N)
    (m z : Fin 6 → ℝ) :
    let M := diagonal m
    let T := diagonal z
    ∃ D R : 𝕄, Dᵀ = D ∧ D.trace = 0 ∧ Rᵀ = R ∧ (∀ i, R i i = 0) ∧
      ‖S‖ ^ 2 = ‖D‖ ^ 2 + ‖R‖ ^ 2 ∧
      (S * M * Sᵀ).trace = (D * M * Dᵀ).trace + (R * M * Rᵀ).trace ∧
      (N * M * Sᵀ).trace = (N * M * Rᵀ).trace ∧ (T * Sᵀ).trace = (T * Dᵀ).trace := by
  intro M T
  let D := diagonal S.diag
  let R := S - D
  have hD : Dᵀ = D := diagonal_transpose _
  have hd : D.trace = 0 := by unfold D; rw [trace_diagonal]; exact hs₀
  have hR : Rᵀ = R := by unfold R; rw [transpose_sub, hs, hD]
  have hz (i : Fin 6) : R i i = 0 := by simp [R, D]
  have hS : S = D + R := by unfold R; rw [add_comm, sub_add_cancel]
  have hT : (T * Rᵀ).trace = 0 := by
    rw [← trace_transpose, transpose_mul, transpose_transpose, self_ak_diag_pair]
    simp only [hz, zero_mul, sum_const_zero]
  have hRD : (R * Dᵀ).trace = 0 := by
    rw [self_ak_diag_pair]
    simp only [hz, zero_mul, sum_const_zero]
  have hDR : (D * Rᵀ).trace = 0 := by
    rw [← trace_transpose, transpose_mul, transpose_transpose, hRD]
  have hx (A : 𝕄) (ha : ∀ i, A i i = 0) : (A * M * Dᵀ).trace = 0 := by
    rw [self_ak_diag_pair]
    simp only [M, mul_diagonal, ha, zero_mul, sum_const_zero]
  have hMD : (D * M * Rᵀ).trace = 0 :=
    (self_ak_swap M D R (diagonal_transpose _)).trans (hx R hz)
  refine ⟨D, R, hD, hd, hR, hz, ?_, ?_, ?_, ?_⟩
  · rw [← self_ak_trace, hS, transpose_add, Matrix.add_mul, Matrix.mul_add, Matrix.mul_add,
      trace_add, trace_add, trace_add, hDR, hRD, self_ak_trace, self_ak_trace, add_zero, zero_add]
  · rw [hS, transpose_add, Matrix.add_mul, Matrix.add_mul, Matrix.mul_add, Matrix.mul_add,
      trace_add, trace_add, trace_add, hMD, hx R hz, add_zero, zero_add]
  · rw [hS, transpose_add, Matrix.mul_add, trace_add, hx N (self_ak_skew_diag N hn), zero_add]
  · rw [hS, transpose_add, Matrix.mul_add, trace_add, hT, add_zero]

/-- Cauchy–Schwarz for the scalar coupling to the trace-free diagonal part. -/
theorem self_ak_trace_bound (T D : 𝕄) (hd : D.trace = 0) :
    |(T * Dᵀ).trace| ≤ ‖T‖ * ‖D‖ := by
  apply le_of_sq_le_sq _ (by positivity)
  rw [sq_abs, mul_pow]
  exact (self_ak_pair_sq T D hd).trans (mul_le_mul_of_nonneg_right
    (sub_le_self _ (by positivity)) (sq_nonneg _))

end HarmonicMap
