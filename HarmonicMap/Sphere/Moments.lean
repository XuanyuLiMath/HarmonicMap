module

public import HarmonicMap.Defs.Sphere

/-!
# First and second moments of the normalized sphere measure

`∫ ⟪ξ, a⟫ = 0` and `∫ ⟪ξ, a⟫ ⟪ξ, b⟫ = ⟪a, b⟫ / (d + 1)` on `S^d` (coordinate-free form of
`∫ ξᵢ = 0`, `∫ ξᵢ ξⱼ = δᵢⱼ / (d + 1)`), from the `O(d + 1)`-invariance of `volume.toSphere`.
-/

open MeasureTheory
open scoped RealInnerProductSpace

@[expose] public section

namespace HarmonicMap

/-- First sphere moment: `∫_{S^d} ⟪ξ, a⟫ = 0`. -/
theorem sphere_inner_mean_zero (d : ℕ) (a : EuclideanSpace ℝ (Fin (d + 1))) :
    ∫ ξ, ⟪(ξ : EuclideanSpace ℝ (Fin (d + 1))), a⟫
      ∂(sphereMeasure (EuclideanSpace ℝ (Fin (d + 1)))) = 0 := by
  sorry

/-- Second sphere moment: `∫_{S^d} ⟪ξ, a⟫ ⟪ξ, b⟫ = ⟪a, b⟫ / (d + 1)`. -/
theorem sphere_inner_moment (d : ℕ) (a b : EuclideanSpace ℝ (Fin (d + 1))) :
    ∫ ξ, ⟪(ξ : EuclideanSpace ℝ (Fin (d + 1))), a⟫ * ⟪(ξ : EuclideanSpace ℝ (Fin (d + 1))), b⟫
        ∂(sphereMeasure (EuclideanSpace ℝ (Fin (d + 1))))
      = ⟪a, b⟫ / ((d : ℝ) + 1) := by
  sorry

end HarmonicMap
