module

public import Mathlib.Analysis.InnerProductSpace.l2Space

/-!
# Parseval on the closed span of the zonal modes

III.2D.3, `main.tex` lines 11662–11776. Restrict an orthonormal family
to its own closed span so that Parseval only needs approximation of the
profile under consideration.
-/

open Submodule
open scoped RealInnerProductSpace

public section

namespace HarmonicMap

/-- Parseval for a vector in the closed span of an orthonormal sequence. -/
theorem self_zonal_closed {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [CompleteSpace E] {P : ℕ → E} (hP : Orthonormal ℝ P) {g : E}
    (hg : g ∈ (Submodule.span ℝ (Set.range P)).topologicalClosure) :
    HasSum (fun j => ⟪P j, g⟫ ^ 2) ⟪g, g⟫ := by
  let K := Submodule.span ℝ (Set.range P)
  let V := K.topologicalClosure
  have hp (j : ℕ) : P j ∈ V := K.le_topologicalClosure (subset_span ⟨j, rfl⟩)
  let Q : ℕ → V := fun j => ⟨P j, hp j⟩
  have hQ : Orthonormal ℝ Q := hP.codRestrict V hp
  have hbot : (Submodule.span ℝ (Set.range Q))ᗮ = ⊥ := by
    apply eq_bot_iff.mpr
    intro x hx
    have hsub : K ≤ (ℝ ∙ (x : E))ᗮ := by
      apply Submodule.span_le.mpr
      rintro _ ⟨j, rfl⟩
      apply mem_orthogonal_singleton_iff_inner_left.mpr
      have hj : Q j ∈ Submodule.span ℝ (Set.range Q) := subset_span ⟨j, rfl⟩
      change ⟪Q j, x⟫ = 0
      exact inner_right_of_mem_orthogonal hj hx
    have hx' : (x : E) ∈ (ℝ ∙ (x : E))ᗮ :=
      K.topologicalClosure_minimal hsub (isClosed_orthogonal _) x.2
    change x = 0
    exact Subtype.ext (inner_self_eq_zero.mp (mem_orthogonal_singleton_iff_inner_left.mp hx'))
  let y : V := ⟨g, hg⟩
  have h := (HilbertBasis.mkOfOrthogonalEqBot hQ hbot).hasSum_inner_mul_inner y y
  rw [HilbertBasis.coe_mkOfOrthogonalEqBot] at h
  simp only [real_inner_comm _ y, ← sq] at h
  exact h

end HarmonicMap
