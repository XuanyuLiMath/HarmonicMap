module

public import HarmonicMap.Analysis.L2Parseval
public import HarmonicMap.Sphere.Parseval
public import HarmonicMap.Sphere.Moments

/-!
# The energy of `⟨ξ, e⟩ g` on the sphere

`∫ |∇(x g)|² = -∫ x² g Δg + ∫ (1 - x²) g²` for `x = ⟨ξ, e⟩`, `|e| = 1` (`main.tex` line 593).
-/

open MeasureTheory Metric
open scoped ContDiff Laplacian RealInnerProductSpace ENNReal

@[expose] public section

namespace HarmonicMap

/-- The energy of `⟨ξ, e⟩ g` (the product rule behind the diagonal term of `[X, x] = 1 - x²`,
`main.tex` line 593): `∫ |∇(x g)|² = -∫ x² g Δg + ∫ (1 - x²) g²` for a unit vector `e`. -/
theorem sphere_energy_inner_mul {d : ℕ} {e : EuclideanSpace ℝ (Fin (d + 1))} (he : ‖e‖ = 1)
    {g : EuclideanSpace ℝ (Fin (d + 1)) → ℝ} (hg : ContDiffOn ℝ ∞ (homExt g) {0}ᶜ) :
    ∫ ξ, gradNormSq (homExt fun ζ => ⟪ζ, e⟫ * g ζ) ξ
        ∂(sphereMeasure (EuclideanSpace ℝ (Fin (d + 1))))
      = -(∫ ξ, ⟪(ξ : EuclideanSpace ℝ (Fin (d + 1))), e⟫ ^ 2 * (g ξ * Δ (homExt g) ξ)
          ∂(sphereMeasure (EuclideanSpace ℝ (Fin (d + 1)))))
        + ∫ ξ, (1 - ⟪(ξ : EuclideanSpace ℝ (Fin (d + 1))), e⟫ ^ 2) * g ξ ^ 2
          ∂(sphereMeasure (EuclideanSpace ℝ (Fin (d + 1)))) := by
  sorry

end HarmonicMap
