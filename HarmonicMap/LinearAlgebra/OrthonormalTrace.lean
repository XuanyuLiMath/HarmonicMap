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
  have hξ0 : ξ ≠ 0 := by rintro rfl; simp at hξ
  set K : Submodule ℝ E := (ℝ ∙ ξ)ᗮ with hK
  have hKd : Module.finrank ℝ K = d := by
    have : Fact (Module.finrank ℝ E = d + 1) := ⟨hE⟩
    exact Submodule.finrank_orthogonal_span_singleton hξ0
  -- an orthonormal basis of `K = ξᗮ` that diagonalizes the compression of `Lᵗ L`
  set A : K →L[ℝ] F := L ∘L K.subtypeL with hA
  have hsym : ((ContinuousLinearMap.adjoint A ∘L A : K →L[ℝ] K) : K →ₗ[ℝ] K).IsSymmetric :=
    fun x y => by
      simp only [ContinuousLinearMap.coe_coe, ContinuousLinearMap.comp_apply]
      rw [ContinuousLinearMap.adjoint_inner_left, ContinuousLinearMap.adjoint_inner_right]
  set v := hsym.eigenvectorBasis hKd with hv
  have hvA : ∀ i j, i ≠ j → ⟪A (v i), A (v j)⟫ = 0 := fun i j hij => by
    rw [← ContinuousLinearMap.adjoint_inner_left]
    have h := hsym.apply_eigenvectorBasis hKd i
    simp only [ContinuousLinearMap.coe_coe, ContinuousLinearMap.comp_apply] at h
    rw [h, real_inner_smul_left, v.inner_eq_zero hij, mul_zero]
  -- adjoin `ξ`
  set w : Fin (d + 1) → E := Fin.cons ξ fun i => (v i : E) with hw
  have hξv : ∀ i, ⟪ξ, (v i : E)⟫ = 0 := fun i =>
    Submodule.mem_orthogonal_singleton_iff_inner_right.1 (v i).2
  have hon : Orthonormal ℝ w := by
    refine ⟨fun i => ?_, fun i j hij => ?_⟩
    · refine Fin.cases ?_ (fun i => ?_) i
      · simpa [hw] using hξ
      · have h : ‖(v i : E)‖ = 1 := v.norm_eq_one i
        simpa [hw] using h
    · revert hij
      refine Fin.cases ?_ (fun i => ?_) i <;> refine Fin.cases ?_ (fun j => ?_) j
      · intro h; exact absurd rfl h
      · intro _; simpa [hw] using hξv j
      · intro _; simpa [hw, real_inner_comm] using hξv i
      · intro h
        have hne : i ≠ j := fun e => h (by rw [e])
        simpa [hw] using v.inner_eq_zero hne
  have hcard : Fintype.card (Fin (d + 1)) = Module.finrank ℝ E := by simp [hE]
  have hspan : ⊤ ≤ Submodule.span ℝ (Set.range w) :=
    (hon.linearIndependent.span_eq_top_of_card_eq_finrank' hcard).ge
  refine ⟨OrthonormalBasis.mk hon hspan, by simp [hw], fun i j hij => ?_⟩
  simpa [hw, hA] using hvA i j hij

/-- The trace over an orthonormal basis `b` of the product of two columns
`p b - (y · b) f - (x · b) f'` and `q b - (y · b) g - (x · b) g'`. -/
theorem sum_inner_rotation_deriv {F κ : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F]
    [Fintype κ] (b : OrthonormalBasis κ ℝ F) (x y f f' g g' : F) (p q : ℝ) :
    ∑ α, ⟪p • b α - ⟪y, b α⟫ • f - ⟪x, b α⟫ • f', q • b α - ⟪y, b α⟫ • g - ⟪x, b α⟫ • g'⟫
      = Fintype.card κ * (p * q) - p * (⟪y, g⟫ + ⟪x, g'⟫) - q * (⟪y, f⟫ + ⟪x, f'⟫)
        + ‖y‖ ^ 2 * ⟪f, g⟫ + ⟪x, y⟫ * (⟪f, g'⟫ + ⟪f', g⟫) + ‖x‖ ^ 2 * ⟪f', g'⟫ := by
  have h : ∀ α, ⟪p • b α - ⟪y, b α⟫ • f - ⟪x, b α⟫ • f', q • b α - ⟪y, b α⟫ • g - ⟪x, b α⟫ • g'⟫
      = p * q - p * (⟪y, b α⟫ * ⟪b α, g⟫ + ⟪x, b α⟫ * ⟪b α, g'⟫)
        - q * (⟪y, b α⟫ * ⟪b α, f⟫ + ⟪x, b α⟫ * ⟪b α, f'⟫)
        + ⟪y, b α⟫ * ⟪b α, y⟫ * ⟪f, g⟫ + ⟪x, b α⟫ * ⟪b α, y⟫ * (⟪f, g'⟫ + ⟪f', g⟫)
        + ⟪x, b α⟫ * ⟪b α, x⟫ * ⟪f', g'⟫ := fun α => by
    have h1 : ⟪b α, b α⟫ = 1 := by rw [real_inner_self_eq_norm_sq, b.norm_eq_one]; norm_num
    simp only [inner_sub_left, inner_sub_right, real_inner_smul_left, real_inner_smul_right, h1,
      real_inner_comm (b α) f, real_inner_comm (b α) f', real_inner_comm (b α) y,
      real_inner_comm (b α) x]
    ring
  simp only [h, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum, ← Finset.sum_mul,
    b.sum_inner_mul_inner, Finset.sum_const, Finset.card_univ, nsmul_eq_mul,
    real_inner_self_eq_norm_sq]
  ring

end HarmonicMap
