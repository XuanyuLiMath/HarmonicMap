module

public import HarmonicMap.Defs.RoundHarmonics
public import HarmonicMap.Defs.Calculus
public import HarmonicMap.Calculus.HomExt
public import HarmonicMap.Sphere.Measure
public import HarmonicMap.Sphere.RoundHarmonics
public import HarmonicMap.Sphere.SpectralGap

/-!
# The energy defect (`eq:defect`)

`main.tex` lines 341–354, general `d` and general (finite-dimensional) target. For a smooth `u`
on `S^d` with mean `ū` and first harmonic `v`,
`E - d (∫‖u‖² - ‖ū‖²) ≥ (d + 2) ∫ ‖u - ū - v‖²` (the paper's `E - dc ≥ (d + 2)(c - s)`), and the
equality case: `E ≤ d (∫‖u‖² - ‖ū‖²)` forces `u = ū + v` on the sphere.
-/

open MeasureTheory Metric
open scoped ContDiff

@[expose] public section

namespace HarmonicMap

/-- Orthogonal energy split `E = d ∫ ‖v‖² + ∫ |∇w|²` for `u = ū + v + w`. -/
theorem energy_split_firstHarmonic (d : ℕ) {F : Type*} [NormedAddCommGroup F]
    [InnerProductSpace ℝ F] [FiniteDimensional ℝ F]
    (u : EuclideanSpace ℝ (Fin (d + 1)) → F) (hu : ContDiffOn ℝ ∞ (homExt u) {0}ᶜ) :
    ∫ ξ, gradNormSq (homExt u) ξ ∂(sphereMeasure (EuclideanSpace ℝ (Fin (d + 1))))
      = (d : ℝ) * (∫ ξ, ‖firstHarmonic u ξ‖ ^ 2
          ∂(sphereMeasure (EuclideanSpace ℝ (Fin (d + 1))))) +
        ∫ ξ, gradNormSq (homExt (fun η => u η - sphereAverage u - firstHarmonic u η)) ξ
          ∂(sphereMeasure (EuclideanSpace ℝ (Fin (d + 1)))) := by
  sorry

/-- `eq:defect`: `(d + 2) ∫ ‖u - ū - v‖² ≤ E - d (∫ ‖u‖² - ‖ū‖²)`. -/
theorem energy_defect_ge (d : ℕ) {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F]
    [FiniteDimensional ℝ F] (u : EuclideanSpace ℝ (Fin (d + 1)) → F)
    (hu : ContDiffOn ℝ ∞ (homExt u) {0}ᶜ) :
    ((d : ℝ) + 2) * ∫ ξ, ‖u ξ - sphereAverage u - firstHarmonic u ξ‖ ^ 2
        ∂(sphereMeasure (EuclideanSpace ℝ (Fin (d + 1)))) ≤
      ∫ ξ, gradNormSq (homExt u) ξ ∂(sphereMeasure (EuclideanSpace ℝ (Fin (d + 1)))) -
        d * (∫ ξ, ‖u ξ‖ ^ 2 ∂(sphereMeasure (EuclideanSpace ℝ (Fin (d + 1)))) -
          ‖sphereAverage u‖ ^ 2) := by
  sorry

/-- Equality case of `eq:defect`: if `E ≤ d (∫ ‖u‖² - ‖ū‖²)` then `u = ū + v` on `S^d`. -/
theorem eq_affine_of_energy_le (d : ℕ) {F : Type*} [NormedAddCommGroup F]
    [InnerProductSpace ℝ F] [FiniteDimensional ℝ F] (u : EuclideanSpace ℝ (Fin (d + 1)) → F)
    (hu : ContDiffOn ℝ ∞ (homExt u) {0}ᶜ)
    (hE : ∫ ξ, gradNormSq (homExt u) ξ ∂(sphereMeasure (EuclideanSpace ℝ (Fin (d + 1)))) ≤
      d * (∫ ξ, ‖u ξ‖ ^ 2 ∂(sphereMeasure (EuclideanSpace ℝ (Fin (d + 1)))) -
        ‖sphereAverage u‖ ^ 2)) :
    ∀ ξ ∈ sphere (0 : EuclideanSpace ℝ (Fin (d + 1))) 1,
      u ξ = sphereAverage u + firstHarmonic u ξ := by
  sorry

end HarmonicMap
