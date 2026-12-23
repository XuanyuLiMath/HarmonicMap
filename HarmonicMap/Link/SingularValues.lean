module

public import HarmonicMap.Link.Array

/-!
# Singular vectors of `du` and the components `u · b` of a link

For every `d`; shared with Part III. In an orthonormal basis of the tangent space that diagonalizes
`Fᵗ F`, `F = du`, the values `Z_i` of `du` are orthogonal, `∑ |Z_i|² = |∇u|²` and
`∑ |Z_i|⁴ = tr Q²`.
-/

open MeasureTheory Metric
open scoped ContDiff RealInnerProductSpace

@[expose] public section

namespace HarmonicMap

variable {d k : ℕ}

/-- `ℝ^{n+1}`, the ambient space of `S^n`. -/
local notation "𝔼 " n:max => EuclideanSpace ℝ (Fin (n + 1))

/-- The values of `du` on an orthonormal basis of the tangent space that diagonalizes `Fᵗ F`. -/
theorem exists_singular_values {u : (𝔼 d) → 𝔼 k} (hu : IsSmoothLink d k u) {ξ : 𝔼 d}
    (hξ : ξ ∈ sphere (0 : 𝔼 d) 1) :
    ∃ Z : Fin d → 𝔼 k, (∀ i j, i ≠ j → ⟪Z i, Z j⟫ = 0) ∧ (∀ i, ⟪u ξ, Z i⟫ = 0) ∧
      ∑ i, ‖Z i‖ ^ 2 = gradNormSq (homExt u) ξ ∧ ∑ i, (‖Z i‖ ^ 2) ^ 2 = gramNormSq u ξ ∧
      ∀ w, ∑ i, ⟪Z i, w⟫ ^ 2 = ∑ i, ⟪conformalField u (EuclideanSpace.single i 1) ξ, w⟫ ^ 2 := by
  have hξn : ‖ξ‖ = 1 := mem_sphere_zero_iff_norm.mp hξ
  have hξ0 : ξ ≠ 0 := by rintro rfl; simp at hξn
  set L : (𝔼 d) →L[ℝ] 𝔼 k := fderiv ℝ (homExt u) ξ with hL
  obtain ⟨b, hb0, hb⟩ := exists_orthonormalBasis_diagonal (d := d) (by simp) hξn L
  have h0 : L (b 0) = 0 := by rw [hb0]; exact fderiv_homExt_apply_self_eq_zero hu.contDiffOn hξ0
  set e := EuclideanSpace.basisFun (Fin (d + 1)) ℝ with he
  have hw : ∀ w, ∑ i : Fin d, ⟪L (b i.succ), w⟫ ^ 2 = ∑ i, ⟪L (e i), w⟫ ^ 2 := fun w => by
    rw [← sum_sq_inner_apply_orthonormalBasis b e L w, Fin.sum_univ_succ, h0]
    simp
  have hes : ∀ i, e i = EuclideanSpace.single i 1 := fun i => EuclideanSpace.basisFun_apply _ _ _
  refine ⟨fun i => L (b i.succ), hb, fun i => inner_conformalField_eq_zero hu _ hξ, ?_, ?_,
    fun w => ?_⟩
  · rw [gradNormSq_homExt_eq_sum_conformalField]
    have h := sum_normSq_apply_orthonormalBasis b e L
    rw [Fin.sum_univ_succ, h0] at h
    simpa [hes, conformalField, hL] using h
  · have h1 : gramNormSq u ξ = ∑ j, ∑ i, ⟪L (e i), L (e j)⟫ ^ 2 := by
      rw [Finset.sum_comm]
      simp only [gramNormSq, hes, conformalField, hL]
    have h2 : ∀ i : Fin d, ∑ j, ⟪L (e j), L (b i.succ)⟫ ^ 2
        = (‖L (b i.succ)‖ ^ 2) ^ 2 := fun i => by
      rw [← hw, Finset.sum_eq_single i]
      · rw [real_inner_self_eq_norm_sq]
      · intro j _ hj; rw [hb j i hj]; ring
      · simp
    rw [h1]
    simp only [← hw]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [← h2 i]
    exact Finset.sum_congr rfl fun j _ => by rw [real_inner_comm]
  · rw [hw w]; simp only [hes, conformalField, hL]

/-- `|d(u · b)|² = ∑_i (∂_i u · b)²`. -/
theorem gradNormSq_homExt_inner {u : (𝔼 d) → 𝔼 k} (hu : ContDiffOn ℝ ∞ (homExt u) {0}ᶜ) (b : 𝔼 k)
    {ξ : 𝔼 d} (hξ : ξ ∈ sphere (0 : 𝔼 d) 1) :
    gradNormSq (homExt fun ζ => (⟪u ζ, b⟫ : ℝ)) ξ
      = ∑ i, ⟪conformalField u (EuclideanSpace.single i 1) ξ, b⟫ ^ 2 := by
  have hb : ContDiffOn ℝ ∞ (homExt fun _ : 𝔼 d => b) {0}ᶜ := contDiffOn_const
  have h0 : ∀ v, conformalField (fun _ : 𝔼 d => b) v ξ = 0 := fun v => by
    have : homExt (fun _ : 𝔼 d => b) = fun _ => b := rfl
    simp [conformalField, this]
  have h1 : ∀ v, fderiv ℝ (homExt fun ζ => (⟪u ζ, b⟫ : ℝ)) ξ v = ⟪conformalField u v ξ, b⟫ :=
    fun v => by
      rw [fderiv_homExt_inner hu (f := fun _ => b) hb hξ v, h0, inner_zero_right, add_zero]
  have h2 := sum_sq_inner_apply_orthonormalBasis (stdOrthonormalBasis ℝ (𝔼 d))
    (EuclideanSpace.basisFun (Fin (d + 1)) ℝ) (fderiv ℝ (homExt u) ξ) b
  simp only [gradNormSq, h1, Real.norm_eq_abs, sq_abs]
  simpa only [conformalField, EuclideanSpace.basisFun_apply] using h2

/-- `(Z_v · b)² ≤ |Z_v|² (1 - (u · b)²)` for a unit vector `b`. -/
theorem sq_inner_conformalField_le {u : (𝔼 d) → 𝔼 k} (hu : IsSmoothLink d k u) {b : 𝔼 k}
    (hb : ‖b‖ = 1) (v : 𝔼 d) {ξ : 𝔼 d} (hξ : ξ ∈ sphere (0 : 𝔼 d) 1) :
    ⟪conformalField u v ξ, b⟫ ^ 2 ≤ ‖conformalField u v ξ‖ ^ 2 * (1 - ⟪u ξ, b⟫ ^ 2) := by
  have hx : ‖u ξ‖ = 1 := mem_sphere_zero_iff_norm.mp (hu.mapsTo_sphere ξ hξ)
  set Z := conformalField u v ξ
  have h0 : ⟪u ξ, Z⟫ = 0 := inner_conformalField_eq_zero hu _ hξ
  have h1 : ⟪Z, b⟫ = ⟪Z, b - ⟪u ξ, b⟫ • u ξ⟫ := by
    rw [inner_sub_right, real_inner_smul_right, real_inner_comm (u ξ) Z, h0]; ring
  have h2 : ‖b - ⟪u ξ, b⟫ • u ξ‖ ^ 2 = 1 - ⟪u ξ, b⟫ ^ 2 := by
    rw [norm_sub_sq_real, real_inner_smul_right, norm_smul, hb, hx, real_inner_comm,
      Real.norm_eq_abs, mul_one, sq_abs]; ring
  rw [h1, ← h2, ← mul_pow]
  exact sq_le_sq' (by linarith [neg_le_of_abs_le (abs_real_inner_le_norm Z (b - ⟪u ξ, b⟫ • u ξ))])
    (real_inner_le_norm _ _)

/-- `|d(u · b)|² ≤ |∇u|² (1 - (u · b)²)` for a unit vector `b`. -/
theorem gradNormSq_homExt_inner_le {u : (𝔼 d) → 𝔼 k} (hu : IsSmoothLink d k u) {b : 𝔼 k}
    (hb : ‖b‖ = 1) {ξ : 𝔼 d} (hξ : ξ ∈ sphere (0 : 𝔼 d) 1) :
    gradNormSq (homExt fun ζ => (⟪u ζ, b⟫ : ℝ)) ξ
      ≤ gradNormSq (homExt u) ξ * (1 - ⟪u ξ, b⟫ ^ 2) := by
  rw [gradNormSq_homExt_inner hu.contDiffOn b hξ, gradNormSq_homExt_eq_sum_conformalField,
    Finset.sum_mul]
  exact Finset.sum_le_sum fun i _ => sq_inner_conformalField_le hu hb _ hξ

end HarmonicMap
