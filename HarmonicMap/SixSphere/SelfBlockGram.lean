module

public import Mathlib.Analysis.InnerProductSpace.PiL2

/-!
# Common real coordinates for a transverse block

III.2C.3, `main.tex` lines 11380–11442. An orthonormal basis of the
span of the two triples preserves the masses and mixed pairings in
(TM). Absent vector coordinates remain zero in every scalar triple.
-/

open scoped RealInnerProductSpace

public section

namespace HarmonicMap

/-- The same scalar coordinates preserve the norms and all cross terms of both triples. -/
theorem self_block_gram {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (x y : Fin 3 → E) :
    ∃ (n : ℕ) (u v : Fin n → Fin 3 → ℝ),
      (∀ j, x j = 0 → ∀ k, u k j = 0) ∧ (∀ j, y j = 0 → ∀ k, v k j = 0) ∧
      (∀ j, ‖x j‖ ^ 2 = ∑ k, (u k j) ^ 2) ∧ (∀ j, ‖y j‖ ^ 2 = ∑ k, (v k j) ^ 2) ∧
      ∀ j l, ⟪x j, y l⟫ = ∑ k, u k j * v k l := by
  let f : Fin 3 ⊕ Fin 3 → E := Sum.elim x y
  let V := Submodule.span ℝ (Set.range f)
  let : FiniteDimensional ℝ V := FiniteDimensional.span_of_finite ℝ (Set.finite_range f)
  let X : Fin 3 → V := fun j => ⟨x j, Submodule.subset_span ⟨Sum.inl j, rfl⟩⟩
  let Y : Fin 3 → V := fun j => ⟨y j, Submodule.subset_span ⟨Sum.inr j, rfl⟩⟩
  let e := stdOrthonormalBasis ℝ V
  refine ⟨Module.finrank ℝ V, fun k j => ⟪X j, e k⟫, fun k j => ⟪e k, Y j⟫, ?_, ?_,
    fun j => (e.sum_sq_inner_left (X j)).symm, fun j => (e.sum_sq_inner_right (Y j)).symm,
    fun j l => (e.sum_inner_mul_inner (X j) (Y l)).symm⟩
  · intro j hj k
    have hz : X j = 0 := Subtype.ext hj
    simp only [hz, inner_zero_left]
  · intro j hj k
    have hz : Y j = 0 := Subtype.ext hj
    simp only [hz, inner_zero_right]

end HarmonicMap
