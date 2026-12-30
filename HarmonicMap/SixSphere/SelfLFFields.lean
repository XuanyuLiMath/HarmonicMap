module

public import HarmonicMap.Defs.SelfLF
import Mathlib.Tactic.FunProp

/-!
# The three coefficient fields of the high-mean source

III.6B.1 of `main.tex`, (EV1). Each row is a continuous linear
combination of the profile and its weighted derivative. The matrix
rows preserve the trace-free symmetric and skew subspaces.
-/

open Matrix Set
open scoped Matrix.Norms.Frobenius

public section

namespace HarmonicMap

local notation "𝕄" => Matrix (Fin 6) (Fin 6) ℝ

/-- The three rows of a column in (EV1) satisfy the matrix action hypotheses. -/
theorem self_lf_fields (B V : ℝ) {h h' : ℝ → ℝ} {S N S' N' : ℝ → 𝕄}
    (hh : ContinuousOn h (Icc (-1) 1)) (hh' : ContinuousOn h' (Icc (-1) 1))
    (hs : ContinuousOn S (Icc (-1) 1)) (hn : ContinuousOn N (Icc (-1) 1))
    (hs' : ContinuousOn S' (Icc (-1) 1)) (hn' : ContinuousOn N' (Icc (-1) 1))
    (he : ∀ t, (S t)ᵀ = S t ∧ (S t).trace = 0 ∧ (N t)ᵀ = -N t)
    (he' : ∀ t, (S' t)ᵀ = S' t ∧ (S' t).trace = 0 ∧ (N' t)ᵀ = -N' t) :
    let k := fun t => selfLFTrace B V t (h t) (h' t)
    let T := fun t => selfLFSym B V t (S t) (S' t)
    let R := fun t => selfLFSkew B V t (N t) (N' t)
    ContinuousOn k (Icc (-1) 1) ∧ ContinuousOn T (Icc (-1) 1) ∧
      ContinuousOn R (Icc (-1) 1) ∧
      ∀ t, (T t)ᵀ = T t ∧ (T t).trace = 0 ∧ (R t)ᵀ = -R t := by
  intro k T R
  have cu : Continuous (selfLFU B V) := by unfold selfLFU selfLAUB selfLAUV; fun_prop
  have cm : Continuous (selfLFM B V) := by unfold selfLFM selfOCFiveMB selfOCFiveMV; fun_prop
  have cg : Continuous (selfLFG B V) := by unfold selfLFG; fun_prop
  have cd : Continuous (selfLFD B V) := by unfold selfLFD; fun_prop
  refine ⟨?_, ?_, ?_, ?_⟩
  · unfold k selfLFTrace
    fun_prop
  · unfold T selfLFSym
    fun_prop
  · unfold R selfLFSkew
    fun_prop
  · intro t
    obtain ⟨hS, ht, hN⟩ := he t
    obtain ⟨hS', ht', hN'⟩ := he' t
    refine ⟨?_, ?_, ?_⟩
    · simp only [T, selfLFSym, transpose_add, transpose_smul, hS, hS']
    · simp only [T, selfLFSym, trace_add, trace_smul, ht, ht', smul_zero, add_zero]
    · simp only [R, selfLFSkew, transpose_add, transpose_smul, hN, hN', smul_neg, neg_add]

end HarmonicMap
