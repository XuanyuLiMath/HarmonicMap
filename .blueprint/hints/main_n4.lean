-- Glue hint for main_n4 (HarmonicMap/Statement.lean): assembled from its listed children only; statement matches the
-- on-disk signature (an `example`). Compiled with `lake env lean` (exit 0) on 2026-12-14; not part of the build.
import HarmonicMap.Statement
import HarmonicMap.Link.EqAll
import HarmonicMap.Link.Defect
import HarmonicMap.Sphere.Defect
import HarmonicMap.Link.Rigidity
import HarmonicMap.Sphere.Measure

open HarmonicMap MeasureTheory Metric Matrix

-- ===== Completeness glue for main-n4 from its 2 listed children + structure fields =====
example (U : EuclideanSpace ℝ (Fin 4) → EuclideanSpace ℝ (Fin 4))
    (hU : IsStableTangentMap 4 3 U)
    (hnc : ∃ x y, x ≠ 0 ∧ y ≠ 0 ∧ U x ≠ U y) :
    ∃ A : Matrix (Fin 4) (Fin 4) ℝ, Aᵀ * A = 1 ∧
      ∀ x, x ≠ 0 → U x = toEuclideanLin A (‖x‖⁻¹ • x) := by
  have hlink := link_of_homogeneous 3 3 U hU
  have hmem : ∀ z : EuclideanSpace ℝ (Fin 4), z ≠ 0 →
      ‖z‖⁻¹ • z ∈ sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 := by
    intro z hz
    rw [mem_sphere_zero_iff_norm, norm_smul, norm_inv, norm_norm,
      inv_mul_cancel₀ (norm_ne_zero_iff.mpr hz)]
  have hhom : ∀ z : EuclideanSpace ℝ (Fin 4), z ≠ 0 → U (‖z‖⁻¹ • z) = U z := by
    intro z hz
    exact hU.homogeneous ‖z‖⁻¹ (inv_pos.mpr (norm_pos_iff.mpr hz)) z
  obtain ⟨x, y, hx, hy, hxy⟩ := hnc
  have hnc' : ∃ ξ ∈ sphere (0 : EuclideanSpace ℝ (Fin 4)) 1,
      ∃ η ∈ sphere (0 : EuclideanSpace ℝ (Fin 4)) 1, U ξ ≠ U η :=
    ⟨‖x‖⁻¹ • x, hmem x hx, ‖y‖⁻¹ • y, hmem y hy, by rw [hhom x hx, hhom y hy]; exact hxy⟩
  obtain ⟨A, hA, hAeq⟩ := link_classification_d3 U hlink hnc'
  refine ⟨A, hA, ?_⟩
  intro z hz
  rw [← hhom z hz]
  exact hAeq _ (hmem z hz)
