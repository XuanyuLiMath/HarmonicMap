module

public import HarmonicMap.Defs.Link

/-!
# Basic facts about the normalized sphere measure

`sphereMeasure` is a probability measure; a smooth field with vanishing `L²` norm vanishes on the
sphere; a sphere-valued link has `∫ ‖u‖² = 1`.
-/

open MeasureTheory Metric
open scoped ContDiff

@[expose] public section

namespace HarmonicMap

/-- The normalized sphere measure is a probability measure. -/
instance isProbabilityMeasure_sphereMeasure (d : ℕ) :
    IsProbabilityMeasure (sphereMeasure (EuclideanSpace ℝ (Fin (d + 1)))) := by
  sorry

/-- A smooth field on `S^d` with `∫ ‖g‖² = 0` vanishes on the sphere. -/
theorem vanish_of_integral_normSq_zero (d : ℕ) {F : Type*} [NormedAddCommGroup F]
    [InnerProductSpace ℝ F] (g : EuclideanSpace ℝ (Fin (d + 1)) → F)
    (hg : ContDiffOn ℝ ∞ (homExt g) {0}ᶜ)
    (h : ∫ ξ, ‖g ξ‖ ^ 2 ∂(sphereMeasure (EuclideanSpace ℝ (Fin (d + 1)))) = 0) :
    ∀ ξ ∈ sphere (0 : EuclideanSpace ℝ (Fin (d + 1))) 1, g ξ = 0 := by
  sorry

/-- A continuous function on the (compact) unit sphere subtype is integrable for the normalized
sphere measure. -/
theorem integrable_sphere_of_continuous (d : ℕ) {F : Type*} [NormedAddCommGroup F]
    (f : sphere (0 : EuclideanSpace ℝ (Fin (d + 1))) 1 → F) (hf : Continuous f) :
    Integrable f (sphereMeasure (EuclideanSpace ℝ (Fin (d + 1)))) := by
  sorry

/-- The restriction to `S^d` of a field continuous off the origin is integrable for the
normalized sphere measure. -/
theorem integrable_sphere_of_continuousOn (d : ℕ) {G : Type*} [NormedAddCommGroup G]
    (φ : EuclideanSpace ℝ (Fin (d + 1)) → G)
    (hφ : ContinuousOn φ ({0}ᶜ : Set (EuclideanSpace ℝ (Fin (d + 1))))) :
    Integrable (fun ξ : sphere (0 : EuclideanSpace ℝ (Fin (d + 1))) 1 => φ ξ)
      (sphereMeasure (EuclideanSpace ℝ (Fin (d + 1)))) := by
  sorry

/-- A field on `S^d` whose degree-0 extension is continuous off the origin is integrable for the
normalized sphere measure (continuous on a compact space, finite measure). -/
theorem integrable_sphere_of_continuousOn_homExt (d : ℕ) {F : Type*} [NormedAddCommGroup F]
    [InnerProductSpace ℝ F] (g : EuclideanSpace ℝ (Fin (d + 1)) → F)
    (hg : ContinuousOn (homExt g) {0}ᶜ) :
    Integrable (fun ξ : sphere (0 : EuclideanSpace ℝ (Fin (d + 1))) 1 => g ξ)
      (sphereMeasure (EuclideanSpace ℝ (Fin (d + 1)))) := by
  sorry

/-- The restriction to `S^d` of a scalar field whose degree-0 extension is continuous off the
origin is in `L²` of the normalized sphere measure. -/
theorem memLp_sphere_of_continuousOn_homExt (d : ℕ) (g : EuclideanSpace ℝ (Fin (d + 1)) → ℝ)
    (hg : ContinuousOn (homExt g) {0}ᶜ) :
    MemLp (fun ξ : sphere (0 : EuclideanSpace ℝ (Fin (d + 1))) 1 => g ξ) 2
      (sphereMeasure (EuclideanSpace ℝ (Fin (d + 1)))) := by
  sorry

/-- A smooth link `u : S^d → S^k` has `∫ ‖u‖² = 1` for the normalized measure. -/
theorem sphere_integral_normSq_one (d k : ℕ)
    (u : EuclideanSpace ℝ (Fin (d + 1)) → EuclideanSpace ℝ (Fin (k + 1)))
    (hu : IsSmoothLink d k u) :
    ∫ ξ, ‖u ξ‖ ^ 2 ∂(sphereMeasure (EuclideanSpace ℝ (Fin (d + 1)))) = 1 := by
  sorry

/-- Rescaling the raw polar sphere integral: `∫ f ∂(volume.toSphere) = M ∫ f dσ` with
`M = volume.toSphere.real univ`. -/
theorem integral_toSphere_eq_real_smul_sphereMeasure {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasureSpace E] [BorelSpace E]
    [(volume : Measure E).IsAddHaarMeasure] [Nontrivial E] (f : sphere (0 : E) 1 → ℝ) :
    ∫ ξ, f ξ ∂(volume : Measure E).toSphere
      = ((volume : Measure E).toSphere.real Set.univ) * ∫ ξ, f ξ ∂(sphereMeasure E) := by
  sorry

end HarmonicMap
