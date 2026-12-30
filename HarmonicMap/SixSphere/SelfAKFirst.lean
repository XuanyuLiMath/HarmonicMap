module

public import Mathlib.LinearAlgebra.Matrix.Trace
public import Mathlib.Analysis.Matrix.Normed
import Mathlib.Tactic.NormNum.OfScientific
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# The trace terms in the two strong pairings

III.5A.1 of `main.tex`. Expand the first angular mode in the
symmetric, skew and scalar directions for both lines of (5A.1).
-/

open Finset Matrix
open scoped Matrix.Norms.Frobenius

public section

namespace HarmonicMap

local notation "𝕄" => Matrix (Fin 6) (Fin 6) ℝ

/-- Symmetry of the bilinear form induced by the multiplier on the right. -/
theorem self_ak_swap (M A B : 𝕄) (hm : Mᵀ = M) :
    (A * M * Bᵀ).trace = (B * M * Aᵀ).trace := by
  rw [← trace_transpose, transpose_mul, transpose_mul, transpose_transpose, hm,
    Matrix.mul_assoc]

/-- A symmetric multiplier has zero pairing with the skew part. -/
theorem self_ak_skew_trace (T N : 𝕄) (ht : Tᵀ = T) (hn : Nᵀ = -N) :
    (N * T).trace = 0 := by
  have h := trace_transpose (N * T)
  rw [transpose_mul, ht, hn, Matrix.mul_neg, trace_neg, trace_mul_comm] at h
  linarith only [h]

/-- The multiplier on the right in (5A.1), with the factor K included in T. -/
theorem self_ak_first (T S N W : 𝕄) (ht : Tᵀ = T) (hz : T.trace = 0)
    (hn : Nᵀ = -N) (h : ℝ) :
    let M := (Real.sqrt 24 / 4) • T
    let P := S + N - (h / Real.sqrt 6) • (1 : 𝕄)
    let m := fun A B : 𝕄 => (A * M * Bᵀ).trace
    m P P = m S S + 2 * m N S + m N N - h * (T * Sᵀ).trace ∧
    1.6 * m S W - 2 * h * (T * Wᵀ).trace - m P W =
      0.6 * m S W - m N W - 1.5 * h * (T * Wᵀ).trace := by
  intro M P m
  have hm : Mᵀ = M := by unfold M; rw [transpose_smul, ht]
  have hz' : M.trace = 0 := by unfold M; rw [trace_smul, hz, smul_zero]
  have h₆ : Real.sqrt 6 ≠ 0 := (Real.sqrt_pos.mpr (by norm_num : (0 : ℝ) < 6)).ne'
  have h₂₄ : Real.sqrt 24 = 2 * Real.sqrt 6 := by
    rw [show (24 : ℝ) = 2 ^ 2 * 6 by norm_num, Real.sqrt_mul (by norm_num),
      Real.sqrt_sq (by norm_num)]
  have hx (A : 𝕄) : h / Real.sqrt 6 * (M * Aᵀ).trace = h / 2 * (T * Aᵀ).trace := by
    unfold M
    rw [Matrix.smul_mul, trace_smul, smul_eq_mul, h₂₄]
    field_simp
    ring
  have hp (A : 𝕄) : m P A = m S A + m N A - h / 2 * (T * Aᵀ).trace := by
    unfold m P
    rw [Matrix.sub_mul, Matrix.add_mul, Matrix.smul_mul, one_mul,
      Matrix.sub_mul, Matrix.add_mul, Matrix.smul_mul, trace_sub, trace_add,
      trace_smul, smul_eq_mul, hx]
  constructor
  · have he : m P P = m P S + m P N - h / Real.sqrt 6 * (P * M).trace := by
      unfold m
      conv_lhs => arg 1; arg 2; unfold P
      rw [transpose_sub, transpose_add, transpose_smul, transpose_one, Matrix.mul_sub,
        Matrix.mul_add, Matrix.mul_smul (P * M), mul_one, trace_sub, trace_add, trace_smul,
        smul_eq_mul]
    have ht' : (P * M).trace = (M * Sᵀ).trace := by
      unfold P
      rw [Matrix.sub_mul, Matrix.add_mul, Matrix.smul_mul, one_mul, trace_sub, trace_add,
        trace_smul, hz', smul_zero, self_ak_skew_trace M N hm hn, add_zero, sub_zero,
        ← trace_transpose (S * M), transpose_mul, hm]
    have hn' : (T * Nᵀ).trace = 0 := by
      rw [hn, Matrix.mul_neg, trace_neg, trace_mul_comm, self_ak_skew_trace T N ht hn, neg_zero]
    have he' : m S N = m N S := self_ak_swap M S N hm
    rw [he, hp, hp, ht', hx, hn', he']
    ring
  · rw [hp]
    ring

end HarmonicMap
