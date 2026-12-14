module

public import HarmonicMap.Defs.RoundHarmonics
public import HarmonicMap.Defs.Calculus
public import HarmonicMap.Sphere.Measure
public import HarmonicMap.Sphere.Moments

/-!
# Degree-one spherical harmonics

The restriction of a linear map to `S^d` is an eigenfunction of the (extrinsic) sphere Laplacian
with eigenvalue `-d` (`main.tex` line 303, `λ₁ = d`), and `firstHarmonic` is the `L²` projection
onto degree-one harmonics (`main.tex` line 344).
-/

open MeasureTheory Metric
open scoped ContDiff RealInnerProductSpace Laplacian

@[expose] public section

namespace HarmonicMap

/-- Pointwise formula for the first harmonic: `v y = (dim E) ∫ ⟪ξ, y⟫ u ξ`. -/
theorem firstHarmonic_apply {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasureSpace E] {F : Type*} [NormedAddCommGroup F]
    [InnerProductSpace ℝ F] [FiniteDimensional ℝ F] (u : E → F)
    (hu : Continuous (fun ξ : sphere (0 : E) 1 => u (ξ : E))) (y : E) :
    firstHarmonic u y
      = (Module.finrank ℝ E : ℝ) • ∫ ξ, ⟪(ξ : E), y⟫ • u (ξ : E) ∂(sphereMeasure E) := by
  sorry

/-- `Δ (homExt L) ξ = -(dim E - 1) • L ξ` on the unit sphere, for a continuous linear map `L`. -/
theorem laplacian_homExt_linear {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F]
    (L : E →L[ℝ] F) (ξ : E) (hξ : ξ ∈ sphere (0 : E) 1) :
    Δ (homExt (fun x => L x)) ξ = (-((Module.finrank ℝ E : ℝ) - 1)) • L ξ := by
  sorry

/-- `firstHarmonic` kills the mean and reproduces the degree-one moments of `u`. -/
theorem firstHarmonic_projection (d : ℕ) {F : Type*} [NormedAddCommGroup F]
    [InnerProductSpace ℝ F] [FiniteDimensional ℝ F] (u : EuclideanSpace ℝ (Fin (d + 1)) → F)
    (hu : ContDiffOn ℝ ∞ (homExt u) {0}ᶜ) :
    (∫ ξ, firstHarmonic u ξ ∂(sphereMeasure (EuclideanSpace ℝ (Fin (d + 1)))) = 0) ∧
    (∀ a : EuclideanSpace ℝ (Fin (d + 1)),
      ∫ ξ, ⟪(ξ : EuclideanSpace ℝ (Fin (d + 1))), a⟫ • firstHarmonic u ξ
          ∂(sphereMeasure (EuclideanSpace ℝ (Fin (d + 1))))
        = ∫ ξ, ⟪(ξ : EuclideanSpace ℝ (Fin (d + 1))), a⟫ • u ξ
          ∂(sphereMeasure (EuclideanSpace ℝ (Fin (d + 1))))) := by
  sorry

/-- The residual `w = u - ū - v` is `L²`-orthogonal to constants and to linear forms. -/
theorem firstHarmonic_residual_moments (d : ℕ) {F : Type*} [NormedAddCommGroup F]
    [InnerProductSpace ℝ F] [FiniteDimensional ℝ F]
    (u : EuclideanSpace ℝ (Fin (d + 1)) → F) (hu : ContDiffOn ℝ ∞ (homExt u) {0}ᶜ) :
    (∫ ξ, (u ξ - sphereAverage u - firstHarmonic u ξ)
        ∂(sphereMeasure (EuclideanSpace ℝ (Fin (d + 1)))) = 0) ∧
    (∀ a : EuclideanSpace ℝ (Fin (d + 1)),
      ∫ ξ, ⟪(ξ : EuclideanSpace ℝ (Fin (d + 1))), a⟫ •
          (u ξ - sphereAverage u - firstHarmonic u ξ)
          ∂(sphereMeasure (EuclideanSpace ℝ (Fin (d + 1)))) = 0) := by
  sorry

/-- The first harmonic `v` is `L²`-orthogonal to the residual `w = u - ū - v`. -/
theorem firstHarmonic_inner_residual_zero (d : ℕ) {F : Type*} [NormedAddCommGroup F]
    [InnerProductSpace ℝ F] [FiniteDimensional ℝ F]
    (u : EuclideanSpace ℝ (Fin (d + 1)) → F) (hu : ContDiffOn ℝ ∞ (homExt u) {0}ᶜ) :
    ∫ ξ, ⟪firstHarmonic u ξ, u ξ - sphereAverage u - firstHarmonic u ξ⟫
        ∂(sphereMeasure (EuclideanSpace ℝ (Fin (d + 1)))) = 0 := by
  sorry

/-- `L²` Pythagoras for `u = ū + v + w`: `∫ ‖u‖² - ‖ū‖² = ∫ ‖v‖² + ∫ ‖w‖²`. -/
theorem sphere_pythagoras (d : ℕ) {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F]
    [FiniteDimensional ℝ F] (u : EuclideanSpace ℝ (Fin (d + 1)) → F)
    (hu : ContDiffOn ℝ ∞ (homExt u) {0}ᶜ) :
    (∫ ξ, ‖u ξ‖ ^ 2 ∂(sphereMeasure (EuclideanSpace ℝ (Fin (d + 1))))) -
        ‖sphereAverage u‖ ^ 2
      = (∫ ξ, ‖firstHarmonic u ξ‖ ^ 2 ∂(sphereMeasure (EuclideanSpace ℝ (Fin (d + 1))))) +
        ∫ ξ, ‖u ξ - sphereAverage u - firstHarmonic u ξ‖ ^ 2
          ∂(sphereMeasure (EuclideanSpace ℝ (Fin (d + 1)))) := by
  sorry

end HarmonicMap
