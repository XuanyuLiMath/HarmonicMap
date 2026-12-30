module

public import HarmonicMap.SixSphere.SelfAngularMatrixMean
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# The weighted matrix contraction in (AX5)

III.2B.3, `main.tex` lines 11154–11178. Pairing the first angular
mode with the centered diagonal matrix gives the mean radius times
the squared Frobenius norm of that matrix.
-/

open Finset Matrix MeasureTheory
open scoped Matrix.Norms.Frobenius

public section

namespace HarmonicMap

local notation "𝕄" => Matrix (Fin 6) (Fin 6) ℝ

/-- The matrix of centered axes is symmetric and trace-free. Its pairing with the
weighted first angular moment is determined by the six singular values. -/
theorem self_axes_mean {ν : Measure ℝ} {r : ℝ → ℝ} {S : ℝ → 𝕄} (α : Fin 6 → ℝ)
    (hi : ∀ i j, Integrable (fun t => r t * S t i j) ν)
    (he : ∀ i j, (∫ t, r t * S t i j ∂ν) =
      if i = j then Real.sqrt 6 / 7 * (α i - (∑ i, α i) / 6) else 0) :
    let M := 75 * Real.pi / 256
    let m := (∑ i, α i) / 6
    let T := (Real.sqrt 6 / (7 * M)) • Matrix.diagonal (fun i => α i - m)
    let U := fun t => ∑ i, ∑ j, T i j * S t i j
    Tᵀ = T ∧ T.trace = 0 ∧ Integrable (fun t => r t * U t) ν ∧
      (∫ t, r t * U t ∂ν) = M * ‖T‖ ^ 2 := by
  intro M m T U
  refine ⟨?_, ?_, ?_⟩
  · unfold T
    rw [transpose_smul, diagonal_transpose]
  · unfold T m
    rw [trace_smul, trace_diagonal, sum_sub_distrib, sum_const, card_univ,
      Fintype.card_fin, nsmul_eq_mul, smul_eq_mul]
    push_cast
    ring
  have hM : 0 < M := by
    unfold M
    positivity
  have hS (i j : Fin 6) : (∫ t, r t * S t i j ∂ν) = M * T i j := by
    rw [he]
    simp only [T, m, Matrix.smul_apply, smul_eq_mul, Matrix.diagonal_apply]
    split
    · field_simp
    · rw [mul_zero, mul_zero]
  have hT : ‖T‖ ^ 2 = ∑ i, ∑ j, T i j ^ 2 := by
    rw [frobenius_norm_def, ← Real.sqrt_eq_rpow]
    simp only [Real.rpow_two, Real.norm_eq_abs, sq_abs]
    exact Real.sq_sqrt (sum_nonneg fun _ _ => sum_nonneg fun _ _ => sq_nonneg _)
  have hU (t : ℝ) : r t * U t = ∑ i, ∑ j, T i j * (r t * S t i j) := by
    simp only [U, mul_sum]
    exact sum_congr rfl fun i _ => sum_congr rfl fun j _ => mul_left_comm _ _ _
  have hI (i j : Fin 6) : Integrable (fun t => T i j * (r t * S t i j)) ν :=
    (hi i j).const_mul _
  simp_rw [hU]
  refine ⟨integrable_finsetSum _ fun i _ => integrable_finsetSum _ fun j _ => hI i j, ?_⟩
  rw [hT, integral_finsetSum _ fun i _ => integrable_finsetSum _ fun j _ => hI i j, mul_sum]
  refine sum_congr rfl fun i _ => ?_
  rw [integral_finsetSum _ fun j _ => hI i j, mul_sum]
  refine sum_congr rfl fun j _ => ?_
  rw [integral_const_mul, hS, mul_left_comm, sq]

end HarmonicMap
