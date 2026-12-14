module

public import Mathlib.Analysis.InnerProductSpace.Adjoint

/-!
# Matrices of linear isometric embeddings

A continuous linear map `ℝⁿ → ℝᵐ` preserving inner products is `Matrix.toEuclideanLin M` for a
matrix `M` with `Mᵀ * M = 1`. This is the common last step of every dimension case of `th:main`
(conclusion form `Aᵀ A = I`, rectangular `A` allowed).
-/

open scoped RealInnerProductSpace

@[expose] public section

namespace HarmonicMap

/-- An inner-product-preserving linear map `ℝⁿ → ℝᵐ` has a matrix `M` with `Mᵀ * M = 1`. -/
theorem exists_transpose_mul_self_of_isometry {n m : ℕ}
    (L : EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin m))
    (hL : ∀ x y, ⟪L x, L y⟫ = ⟪x, y⟫) :
    ∃ M : Matrix (Fin m) (Fin n) ℝ, M.transpose * M = 1 ∧ ∀ ξ, L ξ = Matrix.toEuclideanLin M ξ := by
  sorry

end HarmonicMap
