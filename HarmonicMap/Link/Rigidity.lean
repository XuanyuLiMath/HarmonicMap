module

public import HarmonicMap.Defs.Link
public import HarmonicMap.Defs.RoundHarmonics
public import HarmonicMap.Link.AffineEnergy
public import HarmonicMap.LinearAlgebra.Isometry
public import HarmonicMap.Sphere.Green

/-!
# Rigidity of affine harmonic links

`main.tex` lines 351–354: a smooth harmonic link with positive defect that is affine on the
sphere, `u = ū + v`, has `ū = 0` and `v = A ξ` with `Aᵀ A = 1` (also for rectangular `A`).
-/

open MeasureTheory Metric Matrix

@[expose] public section

namespace HarmonicMap

/-- An affine harmonic link with positive defect is a linear isometric embedding (`d ≥ 1`; on
`S⁰` every map is affine and the statement fails). -/
theorem orthogonal_of_affine (d k : ℕ) (hd : 1 ≤ d)
    (u : EuclideanSpace ℝ (Fin (d + 1)) → EuclideanSpace ℝ (Fin (k + 1)))
    (hu : IsSmoothLink d k u)
    (hharm : IsHarmonicMapOn (homExt u) (sphere 0 1))
    (hc : 0 < 1 - ‖sphereAverage u‖ ^ 2)
    (haff : ∀ ξ ∈ sphere (0 : EuclideanSpace ℝ (Fin (d + 1))) 1,
      u ξ = sphereAverage u + firstHarmonic u ξ) :
    ∃ A : Matrix (Fin (k + 1)) (Fin (d + 1)) ℝ, Aᵀ * A = 1 ∧
      ∀ ξ ∈ sphere (0 : EuclideanSpace ℝ (Fin (d + 1))) 1, u ξ = toEuclideanLin A ξ := by
  sorry

end HarmonicMap
