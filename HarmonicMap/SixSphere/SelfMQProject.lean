module

public import HarmonicMap.SixSphere.SelfAKFrame
import HarmonicMap.SixSphere.SelfAKFirst

/-!
# Projection of the matrix sources in (FL2)

III.6B.4 of `main.tex`. The symmetric trace-free and skew fields
pair only with the corresponding parts of their sources.
-/

open Matrix
open scoped Matrix.Norms.Frobenius

public section

namespace HarmonicMap

local notation "𝕄" => Matrix (Fin 6) (Fin 6) ℝ

/-- Projecting each source to the space of its test matrix preserves both pairings. -/
theorem self_mq_project (G J S N : 𝕄) (hs : Sᵀ = S) (hz : S.trace = 0) (hn : Nᵀ = -N) :
    let A := Real.sqrt 6 • selfAKSym G
    let B := Real.sqrt 6 • selfAKSkew J
    (G * Sᵀ).trace = (A * Sᵀ).trace ∧ (J * Nᵀ).trace = (B * Nᵀ).trace := by
  intro A B
  obtain ⟨-, -, hg, hG, -⟩ := self_ak_frame G
  obtain ⟨hj, -, -, hJ, -⟩ := self_ak_frame J
  constructor
  · conv_lhs => rw [hG]
    simp only [A, hs, Matrix.smul_mul, Matrix.sub_mul, Matrix.add_mul, Matrix.one_mul,
      trace_smul, trace_sub, trace_add, self_ak_skew_trace S _ hs hg, hz, smul_zero,
      add_zero, sub_zero]
  · have hzN : N.trace = 0 := by
      simpa only [Matrix.mul_one] using self_ak_skew_trace 1 N transpose_one hn
    have hpair : (selfAKSym J * Nᵀ).trace = 0 := by
      rw [hn, Matrix.mul_neg, trace_neg, trace_mul_comm, self_ak_skew_trace _ _ hj hn, neg_zero]
    conv_lhs => rw [hJ]
    simp only [B, Matrix.smul_mul, Matrix.sub_mul, Matrix.add_mul, Matrix.one_mul,
      trace_smul, trace_sub, trace_add, hpair, trace_transpose, hzN, smul_zero,
      zero_add, sub_zero]

end HarmonicMap
