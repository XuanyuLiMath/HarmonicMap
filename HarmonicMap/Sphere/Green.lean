module

public import HarmonicMap.Defs.GradInner
public import HarmonicMap.Defs.Sphere

/-!
# Green's identity on the sphere (extrinsic form)

For smooth `f, g` on `S^d`: `∫ ⟨∇f, ∇g⟩ = -∫ ⟨Δf, g⟩` (normalized measure), and its consequence
`∫ Δg = 0`. Calculus is extrinsic: derivatives and Laplacians are those of the degree-0
extensions.
-/

open MeasureTheory
open scoped ContDiff RealInnerProductSpace Laplacian

@[expose] public section

namespace HarmonicMap

/-- Green's first identity on `S^d`, polarized and extrinsic. -/
theorem sphere_green_identity (d : ℕ) {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F]
    (f g : EuclideanSpace ℝ (Fin (d + 1)) → F)
    (hf : ContDiffOn ℝ ∞ (homExt f) {0}ᶜ) (hg : ContDiffOn ℝ ∞ (homExt g) {0}ᶜ) :
    ∫ ξ, gradInner (homExt f) (homExt g) ξ ∂(sphereMeasure (EuclideanSpace ℝ (Fin (d + 1))))
      = - ∫ ξ, ⟪Δ (homExt f) ξ, g ξ⟫ ∂(sphereMeasure (EuclideanSpace ℝ (Fin (d + 1)))) := by
  sorry

/-- `∫_{S^d} Δ g = 0` for smooth `g` (the closed-manifold divergence identity). -/
theorem sphere_integral_laplacian_zero (d : ℕ) {F : Type*} [NormedAddCommGroup F]
    [InnerProductSpace ℝ F] (g : EuclideanSpace ℝ (Fin (d + 1)) → F)
    (hg : ContDiffOn ℝ ∞ (homExt g) {0}ᶜ) :
    ∫ ξ, Δ (homExt g) ξ ∂(sphereMeasure (EuclideanSpace ℝ (Fin (d + 1)))) = 0 := by
  sorry

end HarmonicMap
