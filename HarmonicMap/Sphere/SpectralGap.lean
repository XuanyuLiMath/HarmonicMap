module

public import HarmonicMap.Defs.Sphere
public import HarmonicMap.Defs.Calculus
public import HarmonicMap.Calculus.GradInner
public import HarmonicMap.Sphere.Parseval

/-!
# The second spherical-harmonic eigenvalue gap

`λ₂ = 2(d + 1)` (`main.tex` lines 324–339): a smooth field on `S^d` that is `L²`-orthogonal to
constants and to degree-one harmonics satisfies `∫ |∇g|² ≥ 2(d + 1) ∫ |g|²`.
-/

open MeasureTheory
open scoped ContDiff RealInnerProductSpace

@[expose] public section

namespace HarmonicMap

/-- Scalar spectral gap above the first spherical harmonics on `S^d`: a smooth real function
orthogonal to constants and to linear forms has `∫ |∇g|² ≥ 2(d + 1) ∫ g²`. -/
theorem spectral_gap_scalar (d : ℕ) (g : EuclideanSpace ℝ (Fin (d + 1)) → ℝ)
    (hg : ContDiffOn ℝ ∞ (homExt g) {0}ᶜ)
    (h0 : ∫ ξ, g ξ ∂(sphereMeasure (EuclideanSpace ℝ (Fin (d + 1)))) = 0)
    (h1 : ∀ a : EuclideanSpace ℝ (Fin (d + 1)),
      ∫ ξ, ⟪(ξ : EuclideanSpace ℝ (Fin (d + 1))), a⟫ • g ξ
          ∂(sphereMeasure (EuclideanSpace ℝ (Fin (d + 1)))) = 0) :
    2 * ((d : ℝ) + 1) * ∫ ξ, ‖g ξ‖ ^ 2 ∂(sphereMeasure (EuclideanSpace ℝ (Fin (d + 1))))
      ≤ ∫ ξ, gradNormSq (homExt g) ξ ∂(sphereMeasure (EuclideanSpace ℝ (Fin (d + 1)))) := by
  sorry

/-- Spectral gap above the first spherical harmonics on `S^d`. -/
theorem spectral_gap (d : ℕ) {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F]
    [FiniteDimensional ℝ F] (g : EuclideanSpace ℝ (Fin (d + 1)) → F)
    (hg : ContDiffOn ℝ ∞ (homExt g) {0}ᶜ)
    (h0 : ∫ ξ, g ξ ∂(sphereMeasure (EuclideanSpace ℝ (Fin (d + 1)))) = 0)
    (h1 : ∀ a : EuclideanSpace ℝ (Fin (d + 1)),
      ∫ ξ, ⟪(ξ : EuclideanSpace ℝ (Fin (d + 1))), a⟫ • g ξ
          ∂(sphereMeasure (EuclideanSpace ℝ (Fin (d + 1)))) = 0) :
    2 * ((d : ℝ) + 1) * ∫ ξ, ‖g ξ‖ ^ 2 ∂(sphereMeasure (EuclideanSpace ℝ (Fin (d + 1))))
      ≤ ∫ ξ, gradNormSq (homExt g) ξ ∂(sphereMeasure (EuclideanSpace ℝ (Fin (d + 1)))) := by
  sorry

end HarmonicMap
