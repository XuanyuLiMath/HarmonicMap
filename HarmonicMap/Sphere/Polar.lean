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

end HarmonicMap
