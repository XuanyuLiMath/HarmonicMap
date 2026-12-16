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
  -- `M` is the matrix of `L`, so `toEuclideanLin M = L` as a plain linear map.
  obtain ⟨M, hM⟩ :
      ∃ M : Matrix (Fin m) (Fin n) ℝ, Matrix.toEuclideanLin M = L.toLinearMap :=
    ⟨Matrix.toEuclideanLin.symm L.toLinearMap, LinearEquiv.apply_symm_apply _ _⟩
  -- Inner-product preservation says `L* ∘ L = id` at the operator level.
  have hadj : LinearMap.adjoint L.toLinearMap ∘ₗ L.toLinearMap = LinearMap.id := by
    refine LinearMap.ext fun x => ?_
    refine ext_inner_right ℝ fun z => ?_
    rw [LinearMap.comp_apply, LinearMap.adjoint_inner_left, LinearMap.id_apply]
    exact hL x z
  -- Multiplicativity and unit of `toEuclideanLin`, borrowed from the `toLpLin` API.
  have toEuc_mul : ∀ (A : Matrix (Fin n) (Fin m) ℝ) (B : Matrix (Fin m) (Fin n) ℝ),
      Matrix.toEuclideanLin (A * B)
        = Matrix.toEuclideanLin A ∘ₗ Matrix.toEuclideanLin B :=
    fun A B => Matrix.toLpLin_mul 2 2 2 A B
  have toEuc_one : Matrix.toEuclideanLin (1 : Matrix (Fin n) (Fin n) ℝ) = LinearMap.id :=
    Matrix.toLpLin_one 2
  refine ⟨M, ?_, ?_⟩
  · -- `Mᵀ * M = 1` follows by injectivity of `toEuclideanLin` and the adjoint identity.
    refine Matrix.toEuclideanLin.injective ?_
    rw [← Matrix.conjTranspose_eq_transpose_of_trivial M, toEuc_mul,
      Matrix.toEuclideanLin_conjTranspose_eq_adjoint, hM, toEuc_one]
    exact hadj
  · intro ξ
    rw [hM]
    rfl

end HarmonicMap
