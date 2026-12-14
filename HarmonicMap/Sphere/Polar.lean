module

public import HarmonicMap.Defs.Calculus
public import HarmonicMap.Port.Polar
public import HarmonicMap.Defs.Sphere

/-!
# Radial × angular splitting in polar coordinates

For a radial cutoff `η(‖x‖)` supported away from the origin and a density `H` that is homogeneous
of degree `-2` off the origin, `∫_{ℝ^{d+1}} η(‖x‖) H(x) dx` factors as
`(∫_0^∞ r^d r⁻² η(r) dr) · ∫_{S^d} H` (raw surface measure `volume.toSphere`). This is the
mechanism of `main.tex` `pr:link` (separation of variables), shared by the sphere Green identity
and the second-variation computation. Stated for general `d`.
-/

open MeasureTheory Metric
open scoped ContDiff

@[expose] public section

namespace HarmonicMap

/-- Polar splitting of `∫ η(‖x‖) H(x)` for `H` homogeneous of degree `-2` off the origin. -/
theorem integral_radial_smul_homogeneousNegTwo {d : ℕ}
    (H : EuclideanSpace ℝ (Fin (d + 1)) → ℝ) (η : ℝ → ℝ)
    (hH : ContinuousOn H {0}ᶜ)
    (hHom : ∀ r : ℝ, 0 < r → ∀ x : EuclideanSpace ℝ (Fin (d + 1)), x ≠ 0 →
      H (r • x) = (r ^ 2)⁻¹ * H x)
    (hη : ContDiff ℝ ∞ η) (hηc : HasCompactSupport η) (hη0 : tsupport η ⊆ Set.Ioi 0) :
    ∫ x, η ‖x‖ * H x ∂(volume : Measure (EuclideanSpace ℝ (Fin (d + 1))))
      = (∫ r in Set.Ioi (0 : ℝ), r ^ d * (r ^ 2)⁻¹ * η r)
        * ∫ u : sphere (0 : EuclideanSpace ℝ (Fin (d + 1))) 1, H u
            ∂((volume : Measure (EuclideanSpace ℝ (Fin (d + 1)))).toSphere) := by
  sorry

/-- A smooth radial cutoff supported in `(0, ∞)` with positive weight `∫ r^d r⁻² η(r) dr`. -/
theorem exists_radial_cutoff_pos (d : ℕ) :
    ∃ η : ℝ → ℝ, ContDiff ℝ ∞ η ∧ HasCompactSupport η ∧ tsupport η ⊆ Set.Ioi 0 ∧
      0 < ∫ r in Set.Ioi (0 : ℝ), r ^ d * (r ^ 2)⁻¹ * η r := by
  sorry

/-- General radial × angular splitting: if `f (r • u) = ρ r * a u` on rays, then
`∫ f = (∫_0^∞ r^(dim E - 1) ρ(r) dr) · ∫_{S} a d(volume.toSphere)`. -/
theorem integral_radialAngular_toSphere {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasureSpace E] [BorelSpace E]
    [(volume : Measure E).IsAddHaarMeasure] [Nontrivial E] (ρ : ℝ → ℝ) (a f : E → ℝ)
    (hf : Integrable f (volume : Measure E))
    (hsep : ∀ r : ℝ, 0 < r → ∀ u ∈ sphere (0 : E) 1, f (r • u) = ρ r * a u) :
    ∫ x, f x ∂(volume : Measure E)
      = (∫ r in Set.Ioi (0 : ℝ), r ^ (Module.finrank ℝ E - 1) * ρ r)
        * ∫ u : sphere (0 : E) 1, a (u : E) ∂(volume : Measure E).toSphere := by
  -- Polar coordinates: split `∫ f` into a sphere integral of radial integrals.
  rw [integral_polar (volume : Measure E) f hf]
  -- On each ray, `f (r • u) = ρ r * a u`; integrate out the radial factor.
  have key : ∀ u : sphere (0 : E) 1,
      (∫ r : Set.Ioi (0 : ℝ), f (r.1 • (u : E))
          ∂Measure.volumeIoiPow (Module.finrank ℝ E - 1))
        = (∫ r in Set.Ioi (0 : ℝ), r ^ (Module.finrank ℝ E - 1) * ρ r) * a (u : E) := by
    intro u
    rw [integral_congr_ae (Filter.Eventually.of_forall
        (fun r : Set.Ioi (0 : ℝ) => hsep r.1 r.2 (u : E) u.2)),
      integral_mul_const, integral_ioiPow (Module.finrank ℝ E - 1) ρ]
    simp only [smul_eq_mul]
  rw [integral_congr_ae (Filter.Eventually.of_forall key), integral_const_mul]

end HarmonicMap
