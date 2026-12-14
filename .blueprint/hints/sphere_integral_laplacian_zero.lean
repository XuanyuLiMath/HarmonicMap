-- Glue hint for sphere_integral_laplacian_zero (HarmonicMap/Sphere/Green.lean): derived from its sole child
-- sphere_green_identity. Compiled with `lake env lean` (exit 0) on 2026-12-14; not part of the build.
import HarmonicMap.Sphere.Green
import Mathlib.MeasureTheory.Function.L2Space

open MeasureTheory Metric
open scoped RealInnerProductSpace Laplacian ContDiff

namespace HarmonicMapTest
open HarmonicMap

example (d : ℕ) {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F]
    (g : EuclideanSpace ℝ (Fin (d + 1)) → F)
    (hg : ContDiffOn ℝ ∞ (homExt g) {0}ᶜ) :
    ∫ ξ, Δ (homExt g) ξ ∂(sphereMeasure (EuclideanSpace ℝ (Fin (d + 1)))) = 0 := by
  have key : ∀ e : F, ∫ ξ, ⟪Δ (homExt g) ξ, e⟫
      ∂(sphereMeasure (EuclideanSpace ℝ (Fin (d + 1)))) = 0 := by
    intro e
    have hconst : ContDiffOn ℝ ∞ (homExt (fun _ : EuclideanSpace ℝ (Fin (d + 1)) => e)) {0}ᶜ := by
      show ContDiffOn ℝ ∞ (fun _ : EuclideanSpace ℝ (Fin (d + 1)) => e) {0}ᶜ
      exact contDiffOn_const
    have h := sphere_green_identity d g (fun _ => e) hg hconst
    have hptw : ∀ ξ : EuclideanSpace ℝ (Fin (d + 1)),
        gradInner (homExt g) (homExt (fun _ => e)) ξ = 0 := by
      intro ξ
      have hfd : fderiv ℝ (homExt (fun _ : EuclideanSpace ℝ (Fin (d + 1)) => e)) ξ = 0 := by
        show fderiv ℝ (fun _ : EuclideanSpace ℝ (Fin (d + 1)) => e) ξ = 0
        simp
      simp [gradInner, hfd]
    rw [show (∫ ξ, gradInner (homExt g) (homExt (fun _ => e)) ξ
          ∂(sphereMeasure (EuclideanSpace ℝ (Fin (d + 1))))) = 0 by simp [hptw]] at h
    linarith [h]
  by_cases hC : CompleteSpace F
  · by_cases hI : Integrable
        (fun ξ : sphere (0 : EuclideanSpace ℝ (Fin (d + 1))) 1 =>
          Δ (homExt g) (ξ : EuclideanSpace ℝ (Fin (d + 1))))
        (sphereMeasure (EuclideanSpace ℝ (Fin (d + 1))))
    · refine integral_eq_zero_of_forall_integral_inner_eq_zero ℝ _ hI (fun c => ?_)
      rw [← key c]
      exact integral_congr_ae (Filter.Eventually.of_forall (fun ξ => real_inner_comm _ _))
    · exact integral_undef hI
  · exact integral_of_not_completeSpace hC

end HarmonicMapTest
