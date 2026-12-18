module

public import Mathlib.Analysis.InnerProductSpace.Adjoint
public import Mathlib.Analysis.InnerProductSpace.Spectrum
public import Mathlib.Analysis.InnerProductSpace.PiL2

/-!
# Singular value frames

`main.tex` lines 447–449: source and target orthonormal bases in which a linear map is diagonal
with increasing nonnegative entries. Mathlib has the singular values (`LinearMap.singularValues`)
and the spectral theorem, but not the two bases.
-/

open scoped RealInnerProductSpace

@[expose] public section

namespace HarmonicMap

/-- **Singular value decomposition with ordered entries**: `A e_i = s_i b_i` and `Aᵗ b_i = s_i e_i`
for orthonormal bases `e`, `b` and `0 ≤ s_0 ≤ s_1 ≤ ⋯`. -/
theorem exists_singular_frames {E F : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [NormedAddCommGroup F] [InnerProductSpace ℝ F]
    [FiniteDimensional ℝ F] {n : ℕ} (hE : Module.finrank ℝ E = n) (hF : Module.finrank ℝ F = n)
    (A : E →L[ℝ] F) :
    ∃ (e : OrthonormalBasis (Fin n) ℝ E) (b : OrthonormalBasis (Fin n) ℝ F) (s : Fin n → ℝ),
      (∀ i, 0 ≤ s i) ∧ Monotone s ∧ (∀ i, A (e i) = s i • b i) ∧
        ∀ i, ContinuousLinearMap.adjoint A (b i) = s i • e i := by
  classical
  -- `AᵗA` is self-adjoint, hence symmetric, so the spectral theorem applies.
  have hsa : IsSelfAdjoint (ContinuousLinearMap.adjoint A ∘L A) := by
    change star (ContinuousLinearMap.adjoint A ∘L A) = ContinuousLinearMap.adjoint A ∘L A
    rw [ContinuousLinearMap.star_eq_adjoint, ContinuousLinearMap.adjoint_comp,
      ContinuousLinearMap.adjoint_adjoint]
  have hsym := hsa.isSymmetric
  -- Reverse the (antitone) eigenbasis so that eigenvalues become monotone.
  set e : OrthonormalBasis (Fin n) ℝ E := (hsym.eigenvectorBasis hE).reindex Fin.revPerm with he_def
  have he_eq : ∀ i, e i = (hsym.eigenvectorBasis hE) (Fin.rev i) := by
    intro i
    rw [he_def, OrthonormalBasis.reindex_apply, Fin.revPerm_symm, Fin.revPerm_apply]
  -- The eigen-relation for the reversed basis.
  have hApply : ∀ i, (ContinuousLinearMap.adjoint A ∘L A) (e i)
      = hsym.eigenvalues hE (Fin.rev i) • e i := by
    intro i
    have h := hsym.apply_eigenvectorBasis hE (Fin.rev i)
    rw [ContinuousLinearMap.coe_coe, ← he_eq i] at h
    exact h
  -- Singular values.
  set s : Fin n → ℝ := fun i => ‖A (e i)‖ with hs_def
  have hs_norm : ∀ i, s i = ‖A (e i)‖ := fun i => rfl
  have hs0 : ∀ i, 0 ≤ s i := fun i => norm_nonneg _
  -- `sᵢ² = λ_{rev i}`.
  have hs_sq : ∀ i, s i ^ 2 = hsym.eigenvalues hE (Fin.rev i) := by
    intro i
    have key : ⟪A (e i), A (e i)⟫ = hsym.eigenvalues hE (Fin.rev i) := by
      calc ⟪A (e i), A (e i)⟫
          = ⟪e i, ContinuousLinearMap.adjoint A (A (e i))⟫ :=
            (ContinuousLinearMap.adjoint_inner_right A (e i) (A (e i))).symm
        _ = ⟪e i, (ContinuousLinearMap.adjoint A ∘L A) (e i)⟫ := by
            rw [ContinuousLinearMap.comp_apply]
        _ = ⟪e i, hsym.eigenvalues hE (Fin.rev i) • e i⟫ := by rw [hApply i]
        _ = hsym.eigenvalues hE (Fin.rev i) * ⟪e i, e i⟫ := real_inner_smul_right _ _ _
        _ = hsym.eigenvalues hE (Fin.rev i) := by rw [e.inner_eq_one, mul_one]
    rw [hs_norm i, ← real_inner_self_eq_norm_sq]
    exact key
  -- Monotonicity of `s`: `λ` is antitone and `rev` is antitone, so `λ ∘ rev` is monotone.
  have hmono : Monotone s := by
    have hμ : Monotone (hsym.eigenvalues hE ∘ Fin.rev) :=
      (hsym.eigenvalues_antitone hE).comp Fin.rev_anti
    intro i j hij
    have ei : s i = Real.sqrt (hsym.eigenvalues hE (Fin.rev i)) := by
      rw [← hs_sq i, Real.sqrt_sq (hs0 i)]
    have ej : s j = Real.sqrt (hsym.eigenvalues hE (Fin.rev j)) := by
      rw [← hs_sq j, Real.sqrt_sq (hs0 j)]
    rw [ei, ej]
    exact Real.sqrt_le_sqrt (hμ hij)
  -- Cross terms of `A eᵢ` vanish since the `eᵢ` are eigenvectors of `AᵗA`.
  have hcross : ∀ i j : Fin n, i ≠ j → ⟪A (e i), A (e j)⟫ = 0 := by
    intro i j hij
    calc ⟪A (e i), A (e j)⟫
        = ⟪e i, ContinuousLinearMap.adjoint A (A (e j))⟫ :=
          (ContinuousLinearMap.adjoint_inner_right A (e i) (A (e j))).symm
      _ = ⟪e i, (ContinuousLinearMap.adjoint A ∘L A) (e j)⟫ := by
          rw [ContinuousLinearMap.comp_apply]
      _ = ⟪e i, hsym.eigenvalues hE (Fin.rev j) • e j⟫ := by rw [hApply j]
      _ = hsym.eigenvalues hE (Fin.rev j) * ⟪e i, e j⟫ := real_inner_smul_right _ _ _
      _ = 0 := by rw [e.inner_eq_zero hij, mul_zero]
  -- The normalized columns on the positive part, extended to an orthonormal basis of `F`.
  have hv_ortho : Orthonormal ℝ
      (({i | 0 < s i} : Set (Fin n)).domRestrict (fun i => (s i)⁻¹ • A (e i))) := by
    rw [orthonormal_iff_ite]
    rintro ⟨i, hi⟩ ⟨j, hj⟩
    simp only [Set.domRestrict_apply]
    have hsi : s i ≠ 0 := ne_of_gt hi
    rw [real_inner_smul_left, real_inner_smul_right]
    split_ifs with hij
    · obtain rfl : i = j := Subtype.ext_iff.mp hij
      rw [real_inner_self_eq_norm_sq, ← hs_norm i, pow_two, ← mul_assoc (s i)⁻¹ (s i) (s i),
        inv_mul_cancel₀ hsi, one_mul, inv_mul_cancel₀ hsi]
    · have hij' : i ≠ j := fun h => hij (Subtype.ext h)
      rw [hcross i j hij', mul_zero, mul_zero]
  obtain ⟨b, hb⟩ := hv_ortho.exists_orthonormalBasis_extension_of_card_eq
    (by rw [Fintype.card_fin]; exact hF)
  have hb' : ∀ i, 0 < s i → b i = (s i)⁻¹ • A (e i) := fun i hi => hb i hi
  -- Columns: `A eᵢ = sᵢ bᵢ`.
  have hcol : ∀ i, A (e i) = s i • b i := by
    intro i
    by_cases hi : 0 < s i
    · rw [hb' i hi, smul_smul, mul_inv_cancel₀ (ne_of_gt hi), one_smul]
    · have hsi : s i = 0 := le_antisymm (not_lt.mp hi) (hs0 i)
      have hAe : A (e i) = 0 := norm_eq_zero.mp (by rw [← hs_norm i]; exact hsi)
      rw [hAe, hsi, zero_smul]
  -- Rows: `Aᵗ bᵢ = sᵢ eᵢ`.
  have hadjcol : ∀ i, ContinuousLinearMap.adjoint A (b i) = s i • e i := by
    intro i
    by_cases hi : 0 < s i
    · have hadj : ContinuousLinearMap.adjoint A (A (e i))
          = s i ^ 2 • e i := by
        have h := hApply i
        rw [ContinuousLinearMap.comp_apply] at h
        rw [h, ← hs_sq i]
      rw [hb' i hi, map_smul, hadj, smul_smul, pow_two, ← mul_assoc,
        inv_mul_cancel₀ (ne_of_gt hi), one_mul]
    · have hsi : s i = 0 := le_antisymm (not_lt.mp hi) (hs0 i)
      rw [hsi, zero_smul]
      -- `b i ⟂ range A`, hence `b i ∈ ker Aᵗ`.
      have hzero : ∀ j, ⟪e j, ContinuousLinearMap.adjoint A (b i)⟫ = 0 := by
        intro j
        rw [ContinuousLinearMap.adjoint_inner_right, hcol j, real_inner_smul_left]
        rcases eq_or_ne j i with h | h
        · subst h; rw [hsi, zero_mul]
        · rw [b.inner_eq_zero h, mul_zero]
      have hsum : ContinuousLinearMap.adjoint A (b i)
          = ∑ j, ⟪e j, ContinuousLinearMap.adjoint A (b i)⟫ • e j :=
        (e.sum_repr' _).symm
      rw [hsum]
      apply Finset.sum_eq_zero
      intro j _
      rw [hzero j, zero_smul]
  exact ⟨e, b, s, hs0, hmono, hcol, hadjcol⟩

end HarmonicMap
