module

public import HarmonicMap.SixSphere.SelfAKPair
public import Mathlib.Analysis.InnerProductSpace.PiL2
import HarmonicMap.SixSphere.SelfAKFirst
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Directional estimates for the odd zero-to-one interaction

III.5E.2, (OC5) and (5E.2) of `main.tex`. Pairing with the symmetric and
skew parts of an outer product retains the squared component along the
test direction. The skew estimate leaves this component for the trace.
-/

open Matrix
open scoped RealInnerProductSpace Matrix.Norms.Frobenius

public section

namespace HarmonicMap

local notation "𝔽" => EuclideanSpace ℝ (Fin 6)
local notation "𝕄" => Matrix (Fin 6) (Fin 6) ℝ

private theorem oc_five_outer (a F : 𝔽) :
    let A := vecMulVec (WithLp.ofLp a) (WithLp.ofLp F)
    A.trace = ⟪a, F⟫ ∧ ‖A‖ ^ 2 = ‖a‖ ^ 2 * ‖F‖ ^ 2 ∧
      (A * A).trace = ⟪a, F⟫ ^ 2 ∧
      ∀ M : 𝕄, (A * Mᵀ).trace = ⟪a, Matrix.toEuclideanLin M F⟫ := by
  intro A
  unfold A
  have hd (v w : 𝔽) : WithLp.ofLp v ⬝ᵥ WithLp.ofLp w = ⟪v, w⟫ := by
    simp only [PiLp.inner_apply, RCLike.inner_apply', conj_trivial, dotProduct]
  refine ⟨(trace_vecMulVec _ _).trans (hd a F), ?_, ?_, ?_⟩
  · rw [← self_ak_trace, transpose_vecMulVec, vecMulVec_mul_vecMulVec,
      trace_vecMulVec, dotProduct_smul, smul_eq_mul, hd, hd,
      real_inner_self_eq_norm_sq, real_inner_self_eq_norm_sq, mul_comm]
  · rw [vecMulVec_mul_vecMulVec, trace_vecMulVec, dotProduct_smul, smul_eq_mul,
      hd, hd, real_inner_comm a F, sq]
  · intro M
    rw [vecMulVec_mul, vecMul_transpose, trace_vecMulVec]
    exact hd a (Matrix.toEuclideanLin M F)

private theorem oc_five_transpose (A B : 𝕄) : (Aᵀ * Bᵀ).trace = (A * B).trace := by
  rw [← transpose_mul, trace_transpose, trace_mul_comm]

private theorem oc_five_halves (A : 𝕄) :
    ‖A + Aᵀ‖ ^ 2 = 2 * (‖A‖ ^ 2 + (A * A).trace) ∧
    ‖A - Aᵀ‖ ^ 2 = 2 * (‖A‖ ^ 2 - (A * A).trace) := by
  have h : (Aᵀ * A).trace = ‖A‖ ^ 2 := (trace_mul_comm _ _).trans (self_ak_trace A)
  constructor
  · rw [← self_ak_trace, transpose_add, transpose_transpose, Matrix.add_mul,
      Matrix.mul_add, Matrix.mul_add, trace_add, trace_add, trace_add,
      self_ak_trace, oc_five_transpose, h]
    ring
  · rw [← self_ak_trace, transpose_sub, transpose_transpose, Matrix.sub_mul,
      Matrix.mul_sub, Matrix.mul_sub, trace_sub, trace_sub, trace_sub,
      self_ak_trace, oc_five_transpose, h]
    ring

/-- The directional component used by the scalar row of (OC5). -/
theorem self_oc_five_inner (a F : 𝔽) : ⟪a, F⟫ ^ 2 ≤ ‖a‖ ^ 2 * ‖F‖ ^ 2 := by
  rw [← sq_abs, ← mul_pow]
  exact pow_le_pow_left₀ (abs_nonneg _) (abs_real_inner_le_norm a F) 2

/-- Symmetric trace-free part of the angular-one matrix tested in a fixed direction. -/
theorem self_oc_five_symm (a F : 𝔽) (S : 𝕄) (hs : Sᵀ = S) (ht : S.trace = 0) :
    ⟪a, Matrix.toEuclideanLin S F⟫ ^ 2 ≤
      (‖a‖ ^ 2 * ‖F‖ ^ 2 / 2 + ⟪a, F⟫ ^ 2 / 3) * ‖S‖ ^ 2 := by
  let A := vecMulVec (WithLp.ofLp a) (WithLp.ofLp F)
  obtain ⟨h₁, h₂, h₃, h₄⟩ := oc_five_outer a F
  have he : (Aᵀ * Sᵀ).trace = (A * Sᵀ).trace := by rw [oc_five_transpose, hs]
  have h := self_ak_pair_sq (A + Aᵀ) S ht
  rw [Matrix.add_mul, trace_add, he, h₄, (oc_five_halves A).1, trace_add,
    trace_transpose, h₁, h₂, h₃] at h
  linarith only [h]

/-- The skew row uses only the component orthogonal to the trace direction. -/
theorem self_oc_five_skew (a F : 𝔽) (N : 𝕄) (hn : Nᵀ = -N) :
    ⟪a, Matrix.toEuclideanLin N F⟫ ^ 2 ≤
      (‖a‖ ^ 2 * ‖F‖ ^ 2 - ⟪a, F⟫ ^ 2) / 2 * ‖N‖ ^ 2 := by
  let A := vecMulVec (WithLp.ofLp a) (WithLp.ofLp F)
  obtain ⟨-, h₂, h₃, h₄⟩ := oc_five_outer a F
  have ht : N.trace = 0 := by
    simpa only [mul_one] using self_ak_skew_trace 1 N transpose_one hn
  have he : (Aᵀ * Nᵀ).trace = -(A * Nᵀ).trace := by
    rw [oc_five_transpose, hn, Matrix.mul_neg, trace_neg, neg_neg]
  have h := self_ak_pair_sq (A - Aᵀ) N ht
  rw [Matrix.sub_mul, trace_sub, he, h₄, (oc_five_halves A).2, trace_sub,
    trace_transpose, sub_self, h₂, h₃] at h
  linarith only [h]

end HarmonicMap
