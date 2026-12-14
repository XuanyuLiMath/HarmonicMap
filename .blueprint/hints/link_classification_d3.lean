-- Glue hint for link_classification_d3 (HarmonicMap/Statement.lean): assembled from its listed children only; statement matches the
-- on-disk signature (an `example`). Compiled with `lake env lean` (exit 0) on 2026-12-14; not part of the build.
import HarmonicMap.Statement
import HarmonicMap.Link.EqAll
import HarmonicMap.Link.Defect
import HarmonicMap.Sphere.Defect
import HarmonicMap.Link.Rigidity
import HarmonicMap.Sphere.Measure

open HarmonicMap MeasureTheory Metric Matrix

-- ===== Completeness glue for link-classification-d3 from its 5 listed children =====
example (u : EuclideanSpace ℝ (Fin 4) → EuclideanSpace ℝ (Fin 4))
    (hu : IsStableLink 3 3 u)
    (hnc : ∃ ξ ∈ sphere (0 : EuclideanSpace ℝ (Fin 4)) 1,
      ∃ η ∈ sphere (0 : EuclideanSpace ℝ (Fin 4)) 1, u ξ ≠ u η) :
    ∃ A : Matrix (Fin 4) (Fin 4) ℝ, Aᵀ * A = 1 ∧
      ∀ ξ ∈ sphere (0 : EuclideanSpace ℝ (Fin 4)) 1, u ξ = toEuclideanLin A ξ := by
  have hc := defect_pos 3 3 u hu.toIsSmoothLink hnc
  have hE := energy_le_three_c_d3 u hu
  have hN := sphere_integral_normSq_one 3 3 u hu.toIsSmoothLink
  have haff : ∀ ξ ∈ sphere (0 : EuclideanSpace ℝ (Fin 4)) 1,
      u ξ = sphereAverage u + firstHarmonic u ξ := by
    apply eq_affine_of_energy_le 3 u hu.toIsSmoothLink.contDiffOn
    rw [hN]; push_cast; linarith
  exact orthogonal_of_affine 3 3 (by norm_num) u hu.toIsSmoothLink hu.harmonic hc haff
