module

public import HarmonicMap.Defs.SelfLV

/-!
# Matrix symmetries of the varying source

III.6A.5 and III.6B.3 of `main.tex`. The two terms in each
matrix row of (6A.3) belong to the same symmetry class.
-/

open Matrix
open scoped Matrix.Norms.Frobenius

public section

namespace HarmonicMap

local notation "𝕄" => Matrix (Fin 6) (Fin 6) ℝ

/-- The full varying column satisfies the matrix conditions of (6B.4). -/
theorem self_lv_shape (B V t h : ℝ) (S N : 𝕄) (h' : ℝ) (S' N' : 𝕄)
    (he : Sᵀ = S ∧ S.trace = 0 ∧ Nᵀ = -N)
    (he' : S'ᵀ = S' ∧ S'.trace = 0 ∧ N'ᵀ = -N') :
    selfLUShape (selfLVColumn B V t h S N h' S' N') := by
  obtain ⟨hs, ht, hn⟩ := he
  obtain ⟨hs', ht', hn'⟩ := he'
  simp only [selfLVColumn, selfLVRows, Prod.smul_mk, Prod.mk_add_mk, selfLUShape]
  simp only [transpose_add, transpose_smul, hs, hs', trace_add, trace_smul, ht, ht',
    smul_zero, add_zero, hn, hn', smul_neg, neg_add, and_self]

end HarmonicMap
