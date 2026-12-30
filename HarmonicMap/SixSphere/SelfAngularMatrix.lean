module

public import Mathlib.LinearAlgebra.Matrix.Trace
public import Mathlib.Analysis.Matrix.Normed
import Mathlib.Tactic.Abel
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Trace, symmetric and skew parts of the first angular mode

III.2A.1, `main.tex` lines 10468–10493. With the angular probability
normalization, a linear coefficient matrix has squared mass one sixth
of its squared Frobenius norm.
-/

open Finset Matrix
open scoped Matrix.Norms.Frobenius

public section

namespace HarmonicMap

local notation "𝕄" => Matrix (Fin 6) (Fin 6) ℝ

private theorem angular_frobenius (M : 𝕄) :
    ‖M‖ ^ 2 = ∑ i, ∑ j, M i j ^ 2 := by
  rw [frobenius_norm_def, ← Real.sqrt_eq_rpow]
  simp only [Real.rpow_two, Real.norm_eq_abs, sq_abs]
  exact Real.sq_sqrt (sum_nonneg fun _ _ => sum_nonneg fun _ _ => sq_nonneg _)

private theorem angular_parallelogram (K : 𝕄) :
    ‖K + Kᵀ‖ ^ 2 + ‖K - Kᵀ‖ ^ 2 = 4 * ‖K‖ ^ 2 := by
  have he : ‖K + Kᵀ‖ ^ 2 + ‖K - Kᵀ‖ ^ 2 = 2 * ‖K‖ ^ 2 + 2 * ‖Kᵀ‖ ^ 2 := by
    simp only [angular_frobenius, Matrix.add_apply, Matrix.sub_apply, mul_sum,
      ← sum_add_distrib]
    exact sum_congr rfl fun i _ => sum_congr rfl fun j _ => by ring
  rw [he, frobenius_norm_transpose]
  ring

private theorem angular_centered (M : 𝕄) :
    let t := M.trace / 6
    ‖M - t • (1 : 𝕄)‖ ^ 2 = ‖M‖ ^ 2 - 6 * t ^ 2 := by
  intro t
  have he (i : Fin 6) : (∑ j, (M - t • (1 : 𝕄)) i j ^ 2) =
      (∑ j, M i j ^ 2) + (t ^ 2 - 2 * t * M i i) := by
    have hp (j : Fin 6) : (M - t • (1 : 𝕄)) i j ^ 2 =
        M i j ^ 2 + (if i = j then t ^ 2 - 2 * t * M i i else 0) := by
      by_cases hij : i = j
      · subst j
        simp only [Matrix.sub_apply, Matrix.smul_apply, Matrix.one_apply_eq,
          smul_eq_mul, ite_true]
        ring
      · simp [hij]
    simp only [hp, sum_add_distrib, sum_ite_eq, mem_univ, ite_true]
  have hm : ∑ i, M i i = 6 * t := by
    change M.trace = 6 * t
    unfold t
    ring
  rw [angular_frobenius, angular_frobenius]
  simp only [he, sum_add_distrib, sum_sub_distrib, sum_const, card_univ, Fintype.card_fin,
    nsmul_eq_mul, ← mul_sum, hm]
  push_cast
  ring

/-- Isometric splitting of an arbitrary first-mode matrix, including its trace. -/
theorem self_angular_matrix (M : 𝕄) :
    let t := M.trace / 6
    let K := M - t • (1 : 𝕄)
    let S := (2 * Real.sqrt 6)⁻¹ • (K + Kᵀ)
    let N := (2 * Real.sqrt 6)⁻¹ • (K - Kᵀ)
    Sᵀ = S ∧ S.trace = 0 ∧ Nᵀ = -N ∧ M = t • (1 : 𝕄) + Real.sqrt 6 • (S + N) ∧
      ‖M‖ ^ 2 / 6 = t ^ 2 + ‖S‖ ^ 2 + ‖N‖ ^ 2 := by
  intro t K S N
  have ht : K.trace = 0 := by
    unfold K t
    rw [trace_sub, trace_smul, trace_one, Fintype.card_fin, smul_eq_mul]
    push_cast
    ring
  have hs : Real.sqrt 6 ≠ 0 := (Real.sqrt_pos.mpr (by norm_num : (0 : ℝ) < 6)).ne'
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · unfold S
    rw [transpose_smul, transpose_add, transpose_transpose, add_comm]
  · unfold S
    rw [trace_smul, trace_add, trace_transpose, ht, add_zero, smul_zero]
  · unfold N
    rw [transpose_smul, transpose_sub, transpose_transpose, ← smul_neg, neg_sub]
  · have he : Real.sqrt 6 • (S + N) = K := by
      unfold S N
      rw [← smul_add, show K + Kᵀ + (K - Kᵀ) = K + K by abel, ← two_smul ℝ,
        smul_smul, smul_smul,
        show Real.sqrt 6 * (2 * Real.sqrt 6)⁻¹ * 2 = 1 by field_simp, one_smul]
    rw [he, show K = M - t • (1 : 𝕄) from rfl]
    abel
  · have hc : ‖K‖ ^ 2 = ‖M‖ ^ 2 - 6 * t ^ 2 := angular_centered M
    have he : ‖(2 * Real.sqrt 6)⁻¹‖ ^ 2 = 1 / 24 := by
      rw [Real.norm_eq_abs, sq_abs, inv_pow, mul_pow, Real.sq_sqrt (by norm_num)]
      norm_num
    unfold S N
    rw [norm_smul, norm_smul, mul_pow, mul_pow, he]
    linarith only [angular_parallelogram K, hc]

end HarmonicMap
