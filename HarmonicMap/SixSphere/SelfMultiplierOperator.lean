module

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.Matrix.Normed
public import Mathlib.LinearAlgebra.Matrix.Trace
import HarmonicMap.SixSphere.SelfG8Moments
import Mathlib.Analysis.Matrix.Spectrum
import Mathlib.Tactic.NormNum

/-!
# Spectral bounds for the quadratic multiplier

III.2C.2, `main.tex` lines 11285–11287. The eigenvalues are centered
and their sum of squares is the squared Frobenius norm. Cauchy–Schwarz
on the other five eigenvalues bounds each squared eigenvalue by 20.
-/

open Finset Matrix
open scoped RealInnerProductSpace Matrix.Norms.Frobenius

public section

namespace HarmonicMap

local notation "𝔽" => EuclideanSpace ℝ (Fin 6)
local notation "𝕄" => Matrix (Fin 6) (Fin 6) ℝ

private theorem multiplier_basis_norm (T : 𝕄) (e : OrthonormalBasis (Fin 6) ℝ 𝔽) :
    ∑ k, ‖Matrix.toEuclideanLin T (e k)‖ ^ 2 = ‖T‖ ^ 2 := by
  let R := fun i : Fin 6 => (WithLp.toLp 2 (T i) : 𝔽)
  have hR (i : Fin 6) (w : 𝔽) : ⟪w, R i⟫ = Matrix.toEuclideanLin T w i := by
    simp only [PiLp.inner_apply, RCLike.inner_apply, conj_trivial]
    rfl
  have hT : ‖T‖ ^ 2 = ∑ i, ‖R i‖ ^ 2 := by
    rw [frobenius_norm_def, ← Real.sqrt_eq_rpow]
    simp only [Real.rpow_two, Real.norm_eq_abs, sq_abs, EuclideanSpace.real_norm_sq_eq]
    exact Real.sq_sqrt (sum_nonneg fun _ _ => sum_nonneg fun _ _ => sq_nonneg _)
  simp_rw [EuclideanSpace.real_norm_sq_eq (Matrix.toEuclideanLin T _), ← hR]
  rw [sum_comm, hT]
  exact sum_congr rfl fun i _ => e.sum_sq_inner_right (R i)

/-- The normalized multiplier has a real orthonormal eigenbasis with controlled eigenvalues. -/
theorem self_multiplier_basis (T : 𝕄) (hs : Tᵀ = T) (ht : T.trace = 0) (hn : ‖T‖ ^ 2 = 24) :
    ∃ (e : OrthonormalBasis (Fin 6) ℝ 𝔽) (t : Fin 6 → ℝ),
      (∀ k, Matrix.toEuclideanLin T (e k) = t k • e k) ∧
      ∑ k, t k = 0 ∧ ∑ k, t k ^ 2 = 24 ∧ ∀ k, t k ^ 2 ≤ 20 := by
  have hT : T.IsHermitian := by rw [IsHermitian, conjTranspose_eq_transpose_of_trivial, hs]
  let e := hT.eigenvectorBasis
  let t := hT.eigenvalues
  have he (k : Fin 6) : Matrix.toEuclideanLin T (e k) = t k • e k :=
    congrArg (WithLp.toLp 2) (hT.mulVec_eigenvectorBasis k)
  have h₀ : ∑ k, t k = 0 := hT.trace_eq_sum_eigenvalues.symm.trans ht
  have h₂ : ∑ k, t k ^ 2 = 24 := by
    have h := (multiplier_basis_norm T e).trans hn
    simpa only [he, norm_smul, e.norm_eq_one, mul_one, Real.norm_eq_abs, sq_abs] using h
  refine ⟨e, t, he, h₀, h₂, fun k => ?_⟩
  have h := self_g_eight_moments (v := 24 / 7) h₀ (by rw [h₂]; norm_num)
  exact (h.2.2 k).trans_eq (by norm_num)

/-- The squared operator norm of a normalized trace-free symmetric multiplier is at most 20. -/
theorem self_multiplier_operator (T : 𝕄) (hs : Tᵀ = T) (ht : T.trace = 0)
    (hn : ‖T‖ ^ 2 = 24) (a : 𝔽) :
    ‖Matrix.toEuclideanLin T a‖ ^ 2 ≤ 20 * ‖a‖ ^ 2 := by
  obtain ⟨e, t, he, -, -, hb⟩ := self_multiplier_basis T hs ht hn
  have hT : T.IsHermitian := by rw [IsHermitian, conjTranspose_eq_transpose_of_trivial, hs]
  have hL := isSymmetric_toEuclideanLin_iff.mpr hT
  rw [← e.sum_sq_inner_left (Matrix.toEuclideanLin T a), ← e.sum_sq_inner_left a, mul_sum]
  refine sum_le_sum fun k _ => ?_
  rw [hL a (e k), he, real_inner_smul_right, mul_pow]
  exact mul_le_mul_of_nonneg_right (hb k) (sq_nonneg _)

end HarmonicMap
