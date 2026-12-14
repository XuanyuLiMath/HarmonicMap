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
  sorry

/-- Polarization: `‖A ξ‖² = c` on the unit sphere gives `⟪A x, A y⟫ = c ⟪x, y⟫`. -/
theorem inner_apply_of_normSq_sphere {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F] (A : E →L[ℝ] F) (c : ℝ)
    (h : ∀ ξ ∈ sphere (0 : E) 1, ‖A ξ‖ ^ 2 = c) (x y : E) :
    ⟪A x, A y⟫ = c * ⟪x, y⟫ := by
  sorry

/-- Energy density of an affine link with `c`-conformal linear part: `|∇u|² = c (dim E - 1)`. -/
theorem gradNormSq_homExt_affine {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F]
    (u : E → F) (b : F) (A : E →L[ℝ] F) (c : ℝ)
    (haff : ∀ ξ ∈ sphere (0 : E) 1, u ξ = b + A ξ) (hA : ∀ x y : E, ⟪A x, A y⟫ = c * ⟪x, y⟫)
    (ξ : E) (hξ : ξ ∈ sphere (0 : E) 1) :
    gradNormSq (homExt u) ξ = c * ((Module.finrank ℝ E : ℝ) - 1) := by
  sorry

end HarmonicMap
