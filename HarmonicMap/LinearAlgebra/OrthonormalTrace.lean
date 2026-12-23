module

public import Mathlib.Analysis.InnerProductSpace.Adjoint
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.InnerProductSpace.Spectrum

/-!
# Sums over an orthonormal basis

`∑_i A(e_i, e_i)` does not depend on the orthonormal basis, for a bilinear map `A`; hence neither do
`∑_i ‖T e_i‖²`, `∑_i ⟨S e_i, T e_i⟩` and `∑_i ⟨L e_i, w⟩²`. `exists_orthonormalBasis_diagonal`
completes a unit vector `ξ` to an orthonormal basis whose other members have orthogonal images under
`L`.
-/

open scoped RealInnerProductSpace

@[expose] public section

namespace HarmonicMap

variable {E' F ι ι' : Type*} [NormedAddCommGroup E'] [InnerProductSpace ℝ E']
  [NormedAddCommGroup F] [InnerProductSpace ℝ F] [Fintype ι] [Fintype ι']

/-- The trace `∑_i A(e_i, e_i)` of a bilinear map does not depend on the orthonormal basis. -/
theorem sum_apply_apply_orthonormalBasis (b : OrthonormalBasis ι ℝ E')
    (b' : OrthonormalBasis ι' ℝ E') (A : E' →L[ℝ] E' →L[ℝ] F) :
    ∑ i, A (b i) (b i) = ∑ i, A (b' i) (b' i) := by
  classical
  have h : ∀ i, A (b i) (b i) = ∑ j, ∑ l, (⟪b' j, b i⟫ * ⟪b i, b' l⟫) • A (b' j) (b' l) := by
    intro i
    conv_lhs => rw [← b'.sum_repr' (b i)]
    simp only [map_sum, map_smul, sum_apply, smul_apply,
      Finset.smul_sum, smul_smul]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun l _ => ?_
    rw [real_inner_comm (b i) (b' l), mul_comm]
  simp only [h]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [Finset.sum_comm]
  simp only [← Finset.sum_smul, b.sum_inner_mul_inner]
  rw [Finset.sum_eq_single j]
  · rw [real_inner_self_eq_norm_sq, b'.norm_eq_one]; simp
  · intro l _ hl; rw [b'.inner_eq_zero (Ne.symm hl), zero_smul]
  · simp

/-- The squared Hilbert–Schmidt norm `∑_i ‖T e_i‖²` does not depend on the orthonormal basis. -/
theorem sum_normSq_apply_orthonormalBasis (b : OrthonormalBasis ι ℝ E')
    (b' : OrthonormalBasis ι' ℝ E') (T : E' →L[ℝ] F) :
    ∑ i, ‖T (b i)‖ ^ 2 = ∑ i, ‖T (b' i)‖ ^ 2 := by
  have h := sum_apply_apply_orthonormalBasis b b' ((innerSL ℝ).bilinearComp T T)
  simpa only [ContinuousLinearMap.bilinearComp_apply, innerSL_apply_apply,
    real_inner_self_eq_norm_sq] using h

/-- The Hilbert–Schmidt product `∑_i ⟨S e_i, T e_i⟩` does not depend on the orthonormal basis. -/
theorem sum_inner_apply_orthonormalBasis (b : OrthonormalBasis ι ℝ E')
    (b' : OrthonormalBasis ι' ℝ E') (S T : E' →L[ℝ] F) :
    ∑ i, ⟪S (b i), T (b i)⟫ = ∑ i, ⟪S (b' i), T (b' i)⟫ := by
  have h := sum_apply_apply_orthonormalBasis b b' ((innerSL ℝ).bilinearComp S T)
  simpa only [ContinuousLinearMap.bilinearComp_apply, innerSL_apply_apply] using h

/-- `∑_i ⟨L e_i, w⟩²` does not depend on the orthonormal basis. -/
theorem sum_sq_inner_apply_orthonormalBasis (b : OrthonormalBasis ι ℝ E')
    (b' : OrthonormalBasis ι' ℝ E') (L : E' →L[ℝ] F) (w : F) :
    ∑ i, ⟪L (b i), w⟫ ^ 2 = ∑ i, ⟪L (b' i), w⟫ ^ 2 := by
  have h := sum_normSq_apply_orthonormalBasis b b' ((innerSL ℝ w).comp L)
  simpa only [ContinuousLinearMap.comp_apply, innerSL_apply_apply, Real.norm_eq_abs, sq_abs,
    real_inner_comm] using h

/-- A unit vector `ξ` of a space of dimension `d + 1` is the first member of an orthonormal basis
whose other members have pairwise orthogonal images under `L`: they are eigenvectors of the
compression of `Lᵗ L` to `ξᗮ`. -/
theorem exists_orthonormalBasis_diagonal {E F : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [NormedAddCommGroup F] [InnerProductSpace ℝ F]
    [FiniteDimensional ℝ F] {d : ℕ} (hE : Module.finrank ℝ E = d + 1) {ξ : E} (hξ : ‖ξ‖ = 1)
    (L : E →L[ℝ] F) :
    ∃ b : OrthonormalBasis (Fin (d + 1)) ℝ E, b 0 = ξ ∧
      ∀ i j : Fin d, i ≠ j → ⟪L (b i.succ), L (b j.succ)⟫ = 0 := by
  sorry

end HarmonicMap
