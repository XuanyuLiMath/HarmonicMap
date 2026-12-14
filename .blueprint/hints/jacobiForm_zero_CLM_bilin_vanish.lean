-- Glue hint for jacobiForm_zero_CLM_bilin_vanish (HarmonicMap/Link/JacobiForm.lean): derived from its listed
-- children only; statement identical to the on-disk signature. Compiled with `lake env lean` (exit 0) on 2026-12-14;
-- not part of the build.
import HarmonicMap.Link.JacobiForm
import HarmonicMap.Sphere.Green

open MeasureTheory Metric
open scoped ContDiff Laplacian RealInnerProductSpace

namespace HarmonicMap

theorem node1_test {d k : ℕ}
    (u : EuclideanSpace ℝ (Fin (d + 1)) → EuclideanSpace ℝ (Fin (k + 1)))
    (hu : IsSmoothLink d k u) (hharm : IsHarmonicMapOn (homExt u) (sphere 0 1))
    (K : EuclideanSpace ℝ (Fin (k + 1)) →L[ℝ] EuclideanSpace ℝ (Fin (k + 1)))
    (W : EuclideanSpace ℝ (Fin (d + 1)) → EuclideanSpace ℝ (Fin (k + 1)))
    (hW : ContDiffOn ℝ ∞ (homExt W) ({0}ᶜ : Set (EuclideanSpace ℝ (Fin (d + 1))))) :
    ∫ ξ, (gradInner (homExt W) (homExt (fun ζ => K (u ζ))) ξ
          - gradNormSq (homExt u) ξ * ⟪W ξ, K (u ξ)⟫)
        ∂(sphereMeasure (EuclideanSpace ℝ (Fin (d + 1)))) = 0 := by
  have hKu : ContDiffOn ℝ ∞ (homExt (fun ζ => K (u ζ)))
      ({0}ᶜ : Set (EuclideanSpace ℝ (Fin (d + 1)))) :=
    contDiffOn_homExt_CLM_comp K hu.contDiffOn
  have hgreen := sphere_green_identity d (fun ζ => K (u ζ)) W hKu hW
  have hlap := laplacian_homExt_CLM_comp_link u hu hharm K
  have hcomm : ∀ x, gradInner (homExt W) (homExt (fun ζ => K (u ζ))) x
      = gradInner (homExt (fun ζ => K (u ζ))) (homExt W) x :=
    fun x => gradInner_comm (homExt W) (homExt (fun ζ => K (u ζ))) x
  -- integrability of the two pieces (children)
  have hAint : Integrable
      (fun ξ : sphere (0 : EuclideanSpace ℝ (Fin (d+1))) 1 =>
        gradInner (homExt W) (homExt (fun ζ => K (u ζ))) (ξ : _))
      (sphereMeasure (EuclideanSpace ℝ (Fin (d + 1)))) :=
    integrable_sphere_of_continuousOn d _ (continuousOn_gradInner hW hKu isOpen_compl_singleton)
  have hself : ∀ x, gradInner (homExt u) (homExt u) x = gradNormSq (homExt u) x :=
    fun x => gradInner_self (homExt u) x
  have hgncont : Continuous (fun ξ : sphere (0 : EuclideanSpace ℝ (Fin (d+1))) 1 =>
      gradNormSq (homExt u) (ξ : _)) := by
    have hg := continuousOn_gradInner hu.contDiffOn hu.contDiffOn isOpen_compl_singleton
    have hmem : ∀ ξ : sphere (0 : EuclideanSpace ℝ (Fin (d+1))) 1,
        (ξ : EuclideanSpace ℝ (Fin (d+1))) ∈ ({0}ᶜ : Set _) := by
      intro ξ
      have : (ξ : EuclideanSpace ℝ (Fin (d+1))) ≠ 0 := by
        intro h; have h2 := ξ.2
        rw [mem_sphere_zero_iff_norm, h, norm_zero] at h2; norm_num at h2
      simpa using this
    simpa only [Function.comp_def, hself] using (hg.comp_continuous continuous_subtype_val hmem)
  have hinner : Continuous (fun ξ : sphere (0 : EuclideanSpace ℝ (Fin (d+1))) 1 =>
      (⟪W (ξ : _), K (u (ξ : _))⟫ : ℝ)) :=
    (continuous_sphere_restrict hW.continuousOn).inner
      (K.continuous.comp (continuous_sphere_restrict hu.contDiffOn.continuousOn))
  have hBint : Integrable
      (fun ξ : sphere (0 : EuclideanSpace ℝ (Fin (d+1))) 1 =>
        gradNormSq (homExt u) (ξ : _) * ⟪W (ξ : _), K (u (ξ : _))⟫)
      (sphereMeasure (EuclideanSpace ℝ (Fin (d + 1)))) :=
    integrable_sphere_of_continuous d _ (hgncont.mul hinner)
  -- ∫A = ∫B
  have key : ∫ ξ, gradInner (homExt W) (homExt (fun ζ => K (u ζ))) (ξ : _)
        ∂(sphereMeasure (EuclideanSpace ℝ (Fin (d + 1))))
      = ∫ ξ, gradNormSq (homExt u) (ξ : _) * ⟪W (ξ : _), K (u (ξ : _))⟫
        ∂(sphereMeasure (EuclideanSpace ℝ (Fin (d + 1)))) := by
    have e1 : (fun ξ : sphere (0 : EuclideanSpace ℝ (Fin (d+1))) 1 =>
            gradInner (homExt W) (homExt (fun ζ => K (u ζ))) (ξ : _))
          = (fun ξ : sphere (0 : EuclideanSpace ℝ (Fin (d+1))) 1 =>
            gradInner (homExt (fun ζ => K (u ζ))) (homExt W) (ξ : _)) :=
      funext (fun ξ => hcomm _)
    rw [e1, hgreen, ← integral_neg]
    refine integral_congr_ae (Filter.Eventually.of_forall (fun ξ => ?_))
    dsimp only
    rw [hlap _ ξ.2, real_inner_smul_left, real_inner_comm (W (ξ:_)) (K (u (ξ:_)))]
    ring
  rw [integral_sub hAint hBint, key, sub_self]

end HarmonicMap
