module

public import Mathlib.Analysis.InnerProductSpace.Adjoint
public import Mathlib.Analysis.InnerProductSpace.Dual
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.InnerProductSpace.Spectrum

/-!
# Singular frames of a rectangular matrix

A linear map `A : E → F` with `dim E ≤ dim F` has orthonormal bases `e` of `E` and `b` of `F` with
`A e_i = √l_i b_i` for `i < dim E`, and `l` decreasing (`main.tex` lines 896–898). The square case
with increasing singular values is `exists_singular_frames`.
-/

open scoped RealInnerProductSpace

@[expose] public section

namespace HarmonicMap

/-- Orthonormal bases that diagonalize a linear map into a space of larger dimension, with the
squares `l` of the singular values in decreasing order. -/
theorem exists_matched_frames {n m : ℕ} (hnm : n ≤ m) {E F : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [NormedAddCommGroup F] [InnerProductSpace ℝ F]
    [FiniteDimensional ℝ F] (hE : Module.finrank ℝ E = n) (hF : Module.finrank ℝ F = m)
    (A : E →L[ℝ] F) :
    ∃ (e : OrthonormalBasis (Fin n) ℝ E) (b : OrthonormalBasis (Fin m) ℝ F) (l : Fin n → ℝ),
      Antitone l ∧ (∀ i, 0 ≤ l i) ∧ (∀ i, A (e i) = √(l i) • b (Fin.castLE hnm i)) ∧
        (∀ i, ContinuousLinearMap.adjoint A (b (Fin.castLE hnm i)) = √(l i) • e i) := by
  classical
  have hsym : ((ContinuousLinearMap.adjoint A ∘L A : E →L[ℝ] E) : E →ₗ[ℝ] E).IsSymmetric := by
    intro x y
    simp [ContinuousLinearMap.adjoint_inner_left, ContinuousLinearMap.adjoint_inner_right]
  set e := hsym.eigenvectorBasis hE
  set l := hsym.eigenvalues hE
  have hApply : ∀ i, ContinuousLinearMap.adjoint A (A (e i)) = l i • e i := fun i => by
    have h := hsym.apply_eigenvectorBasis hE i
    rw [ContinuousLinearMap.coe_coe] at h
    exact h
  have hin : ∀ i j, ⟪A (e i), A (e j)⟫ = if i = j then l i else 0 := by
    intro i j
    rw [← ContinuousLinearMap.adjoint_inner_right, hApply j, real_inner_smul_right,
      e.inner_eq_ite]
    split_ifs with h
    · rw [h, mul_one]
    · rw [mul_zero]
  have hl0 : ∀ i, 0 ≤ l i := fun i => by
    have h := hin i i
    rw [ite_eq_left rfl] at h
    rw [← h]
    exact real_inner_self_nonneg
  -- The normalized images, on the indices with `l i > 0`.
  let v : Fin m → F := fun α => if h : (α : ℕ) < n then (√(l ⟨α, h⟩))⁻¹ • A (e ⟨α, h⟩) else 0
  have hv : ∀ i, v (Fin.castLE hnm i) = (√(l i))⁻¹ • A (e i) := fun i => by
    simp [v]
  let s : Set (Fin m) := {α | ∃ i, Fin.castLE hnm i = α ∧ 0 < l i}
  have hortho : Orthonormal ℝ (s.domRestrict v) := by
    rw [orthonormal_iff_ite]
    rintro ⟨_, i, rfl, hi⟩ ⟨_, j, rfl, hj⟩
    simp only [Set.domRestrict_apply, hv, real_inner_smul_left, real_inner_smul_right, hin]
    by_cases hij : i = j
    · subst hij
      have h0 := (Real.sqrt_pos.mpr hi).ne'
      have h1 := Real.mul_self_sqrt hi.le
      simp only [ite_true]
      field_simp
      rw [pow_two, h1]
    · have h2 : ¬ (⟨Fin.castLE hnm i, i, rfl, hi⟩ : s) = ⟨Fin.castLE hnm j, j, rfl, hj⟩ := by
        intro h
        exact hij (Fin.castLE_injective hnm (Subtype.ext_iff.mp h))
      rw [ite_eq_right hij, ite_eq_right h2, mul_zero, mul_zero]
  obtain ⟨b, hb⟩ := hortho.exists_orthonormalBasis_extension_of_card_eq
    (by rw [Fintype.card_fin]; exact hF)
  have hcol : ∀ i, A (e i) = √(l i) • b (Fin.castLE hnm i) := by
    intro i
    rcases (hl0 i).lt_or_eq with hi | hi
    · rw [hb _ ⟨i, rfl, hi⟩, hv, smul_smul, mul_inv_cancel₀ (Real.sqrt_pos.mpr hi).ne', one_smul]
    · have h := hin i i
      rw [ite_eq_left rfl, ← hi] at h
      rw [← hi, Real.sqrt_zero, zero_smul, inner_self_eq_zero.mp h]
  refine ⟨e, b, l, hsym.eigenvalues_antitone hE, hl0, hcol, fun i => ?_⟩
  refine InnerProductSpace.ext_inner_left_basis e.toBasis fun j => ?_
  rw [e.coe_toBasis, ContinuousLinearMap.adjoint_inner_right, hcol j, real_inner_smul_left,
    real_inner_smul_right, b.inner_eq_ite, e.inner_eq_ite]
  by_cases hij : j = i
  · subst hij; simp
  · rw [ite_eq_right hij, ite_eq_right fun h => hij (Fin.castLE_injective hnm h), mul_zero,
      mul_zero]

end HarmonicMap
