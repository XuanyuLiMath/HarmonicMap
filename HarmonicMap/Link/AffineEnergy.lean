module

public import HarmonicMap.Defs.Calculus

/-!
# Affine maps with unit norm on the sphere

`main.tex` lines 351–352. If `ξ ↦ b + A ξ` has unit norm on `S^d`, then `‖A ξ‖² = 1 - ‖b‖²` on
`S^d` (antipodal / parallelogram step); a linear map with constant `‖A ξ‖² = c` on the sphere is
`c`-conformal; and an affine map with `c`-conformal linear part has energy density
`|∇u|² = c (dim E - 1) = c d` on `S^d`. General source and target spaces.
-/

open Metric
open scoped RealInnerProductSpace

@[expose] public section

namespace HarmonicMap

/-- Antipodal step: `‖b + A ξ‖ = 1` on the sphere forces `‖A ξ‖² = 1 - ‖b‖²` there. -/
theorem normSq_apply_of_affine_unit {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F] (A : E →L[ℝ] F) (b : F)
    (hunit : ∀ ξ ∈ sphere (0 : E) 1, ‖b + A ξ‖ = 1) (ξ : E) (hξ : ξ ∈ sphere (0 : E) 1) :
    ‖A ξ‖ ^ 2 = 1 - ‖b‖ ^ 2 := by
  have hnξ : ‖ξ‖ = 1 := mem_sphere_zero_iff_norm.mp hξ
  have hξ' : (-ξ) ∈ sphere (0 : E) 1 :=
    mem_sphere_zero_iff_norm.mpr (by rw [norm_neg]; exact hnξ)
  have h1 : ‖b + A ξ‖ = 1 := hunit ξ hξ
  have h2 : ‖b - A ξ‖ = 1 := by
    have h := hunit (-ξ) hξ'
    rwa [map_neg, ← sub_eq_add_neg] at h
  have e1 : ‖b + A ξ‖ ^ 2 = 1 := by rw [h1]; norm_num
  have e2 : ‖b - A ξ‖ ^ 2 = 1 := by rw [h2]; norm_num
  rw [norm_add_sq_real] at e1
  rw [norm_sub_sq_real] at e2
  linarith

/-- Polarization: `‖A ξ‖² = c` on the unit sphere gives `⟪A x, A y⟫ = c ⟪x, y⟫`. -/
theorem inner_apply_of_normSq_sphere {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F] (A : E →L[ℝ] F) (c : ℝ)
    (h : ∀ ξ ∈ sphere (0 : E) 1, ‖A ξ‖ ^ 2 = c) (x y : E) :
    ⟪A x, A y⟫ = c * ⟪x, y⟫ := by
  -- Homogeneity: `‖A z‖² = c ‖z‖²` for all `z`, by scaling `z` onto the unit sphere.
  have hnorm : ∀ z : E, ‖A z‖ ^ 2 = c * ‖z‖ ^ 2 := by
    intro z
    rcases eq_or_ne z 0 with hz | hz
    · subst hz; simp
    · have hzn : ‖z‖ ≠ 0 := norm_ne_zero_iff.mpr hz
      have hξ : (‖z‖⁻¹ : ℝ) • z ∈ sphere (0 : E) 1 :=
        mem_sphere_zero_iff_norm.mpr (norm_smul_inv_norm hz)
      have hc := h ((‖z‖⁻¹ : ℝ) • z) hξ
      rw [A.map_smul, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr (norm_nonneg z)),
        inv_mul_eq_div, div_pow, div_eq_iff (pow_ne_zero 2 hzn)] at hc
      exact hc
  -- Polarization from the parallelogram-type identity `‖·+·‖² = ‖·‖² + 2⟪·,·⟫ + ‖·‖²`.
  have hpolar := norm_add_sq_real (A x) (A y)
  rw [← A.map_add x y, hnorm (x + y), hnorm x, hnorm y, norm_add_sq_real x y] at hpolar
  linear_combination -hpolar / 2

/-- Energy density of an affine link with `c`-conformal linear part: `|∇u|² = c (dim E - 1)`. -/
theorem gradNormSq_homExt_affine {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F]
    (u : E → F) (b : F) (A : E →L[ℝ] F) (c : ℝ)
    (haff : ∀ ξ ∈ sphere (0 : E) 1, u ξ = b + A ξ) (hA : ∀ x y : E, ⟪A x, A y⟫ = c * ⟪x, y⟫)
    (ξ : E) (hξ : ξ ∈ sphere (0 : E) 1) :
    gradNormSq (homExt u) ξ = c * ((Module.finrank ℝ E : ℝ) - 1) := by
  sorry

end HarmonicMap
