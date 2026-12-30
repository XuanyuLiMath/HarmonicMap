module

public import Mathlib.LinearAlgebra.Matrix.Trace
public import Mathlib.Analysis.Matrix.Normed
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Frobenius pairings and their trace-free part

III.5A.1 of `main.tex`. Write the matrix pairing as the trace
of a product and remove its scalar part before Cauchy–Schwarz.
-/

open Finset Matrix
open scoped Matrix.Norms.Frobenius

public section

namespace HarmonicMap

local notation "𝕄" => Matrix (Fin 6) (Fin 6) ℝ

/-- The entry formula for the matrix norm in the strong comparison. -/
theorem self_ak_frobenius (M : 𝕄) :
    ‖M‖ ^ 2 = ∑ i, ∑ j, M i j ^ 2 := by
  rw [frobenius_norm_def, ← Real.sqrt_eq_rpow]
  simp only [Real.rpow_two, Real.norm_eq_abs, sq_abs]
  exact Real.sq_sqrt (sum_nonneg fun _ _ => sum_nonneg fun _ _ => sq_nonneg _)

/-- Frobenius pairing in coordinates. -/
theorem self_ak_pair (A B : 𝕄) :
    (A * Bᵀ).trace = ∑ i, ∑ j, A i j * B i j := by
  simp only [Matrix.trace, diag_apply, Matrix.mul_apply, transpose_apply]

/-- The matrix norm is the square root of the self-pairing. -/
theorem self_ak_trace (A : 𝕄) : (A * Aᵀ).trace = ‖A‖ ^ 2 := by
  rw [self_ak_pair, self_ak_frobenius]
  simp only [sq]

/-- The trace-free part of a matrix has reduced squared norm. -/
theorem self_ak_center (A : 𝕄) :
    ‖A - (A.trace / 6) • (1 : 𝕄)‖ ^ 2 = ‖A‖ ^ 2 - A.trace ^ 2 / 6 := by
  rw [← self_ak_trace]
  simp only [transpose_sub, transpose_smul, transpose_one, Matrix.sub_mul,
    Matrix.mul_sub, Matrix.mul_smul, Matrix.smul_mul, one_mul, mul_one, trace_sub,
    self_ak_trace, trace_smul, trace_transpose, trace_one, Fintype.card_fin, smul_eq_mul]
  push_cast
  ring

/-- Cauchy–Schwarz for a matrix paired with a trace-free direction. -/
theorem self_ak_pair_sq (A M : 𝕄) (hm : M.trace = 0) :
    (A * Mᵀ).trace ^ 2 ≤ (‖A‖ ^ 2 - A.trace ^ 2 / 6) * ‖M‖ ^ 2 := by
  let P := A - (A.trace / 6) • (1 : 𝕄)
  have he : (P * Mᵀ).trace = (A * Mᵀ).trace := by
    unfold P
    rw [Matrix.sub_mul, Matrix.smul_mul, one_mul, trace_sub, trace_smul, trace_transpose, hm,
      smul_zero, sub_zero]
  rw [← he, ← self_ak_center, self_ak_pair, self_ak_frobenius, self_ak_frobenius]
  have hc := sum_mul_sq_le_sq_mul_sq univ (fun p : Fin 6 × Fin 6 => P p.1 p.2)
    (fun p => M p.1 p.2)
  simp only [Fintype.sum_prod_type] at hc
  exact hc

end HarmonicMap
