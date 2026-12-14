module

public import HarmonicMap.Defs.Link
public import HarmonicMap.Calculus.GradInner
public import HarmonicMap.Calculus.HomExt
public import HarmonicMap.Calculus.Continuity
public import HarmonicMap.Sphere.Green
public import HarmonicMap.Sphere.Measure

/-!
# Algebra of the shifted Jacobi form

`H = Q + h ‖W‖²`: the shift enters linearly (`main.tex` line 287).
-/

open MeasureTheory
open Metric
open scoped ContDiff Laplacian RealInnerProductSpace

@[expose] public section

namespace HarmonicMap

/-- `shiftedJacobiForm h u W = shiftedJacobiForm 0 u W + h ∫ ‖W‖²` for smooth `u`, `W`. -/
theorem shiftedJacobiForm_hShift_eq {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasureSpace E] {F : Type*} [NormedAddCommGroup F]
    [InnerProductSpace ℝ F] {U W : E → F} (h : ℝ)
    (hU : ContDiffOn ℝ ∞ (homExt U) ({0}ᶜ : Set E))
    (hW : ContDiffOn ℝ ∞ (homExt W) ({0}ᶜ : Set E)) :
    shiftedJacobiForm h U W = shiftedJacobiForm 0 U W + h * ∫ ξ, ‖W ξ‖ ^ 2 ∂(sphereMeasure E) := by
  sorry

/-- For a smooth harmonic link `u` and a constant continuous linear map `K`, on the sphere
`Δ (homExt (K ∘ u)) = -|∇u|² • K u` (`homExt (K ∘ u) = K ∘ homExt u` and the harmonic equation). -/
theorem laplacian_homExt_CLM_comp_link {d k : ℕ} {G : Type*} [NormedAddCommGroup G]
    [InnerProductSpace ℝ G]
    (u : EuclideanSpace ℝ (Fin (d + 1)) → EuclideanSpace ℝ (Fin (k + 1)))
    (hu : IsSmoothLink d k u) (hharm : IsHarmonicMapOn (homExt u) (sphere 0 1))
    (K : EuclideanSpace ℝ (Fin (k + 1)) →L[ℝ] G) :
    ∀ ξ ∈ sphere (0 : EuclideanSpace ℝ (Fin (d + 1))) 1,
      Δ (homExt (fun ζ => K (u ζ))) ξ = -(gradNormSq (homExt u) ξ) • K (u ξ) := by
  sorry

/-- Polarized expansion of the Jacobi form of a difference (no harmonicity):
`Q(V - K u) = Q(V) + Q(K u) - 2 B(V, K u)`, `B(X, Y) = ∫ (⟨∇X, ∇Y⟩ - |∇u|² ⟪X, Y⟫)`. -/
theorem shiftedJacobiForm_zero_sub_CLM_expand {d k : ℕ}
    (u : EuclideanSpace ℝ (Fin (d + 1)) → EuclideanSpace ℝ (Fin (k + 1)))
    (hu : IsSmoothLink d k u)
    (K : EuclideanSpace ℝ (Fin (k + 1)) →L[ℝ] EuclideanSpace ℝ (Fin (k + 1)))
    (V : EuclideanSpace ℝ (Fin (d + 1)) → EuclideanSpace ℝ (Fin (k + 1)))
    (hV : ContDiffOn ℝ ∞ (homExt V) ({0}ᶜ : Set (EuclideanSpace ℝ (Fin (d + 1))))) :
    shiftedJacobiForm 0 u (fun ξ => V ξ - K (u ξ))
      = shiftedJacobiForm 0 u V + shiftedJacobiForm 0 u (fun ξ => K (u ξ))
        - 2 * ∫ ξ, (gradInner (homExt V) (homExt (fun ζ => K (u ζ))) ξ
                     - gradNormSq (homExt u) ξ * ⟪V ξ, K (u ξ)⟫)
              ∂(sphereMeasure (EuclideanSpace ℝ (Fin (d + 1)))) := by
  -- Children-derived smoothness of the degree-0 extensions off the origin.
  have huext : ContDiffOn ℝ ∞ (homExt u)
      ({0}ᶜ : Set (EuclideanSpace ℝ (Fin (d + 1)))) := hu.contDiffOn
  have hKuext : ContDiffOn ℝ ∞ (homExt (fun ζ => K (u ζ)))
      ({0}ᶜ : Set (EuclideanSpace ℝ (Fin (d + 1)))) := contDiffOn_homExt_CLM_comp K huext
  -- Continuity off the origin of the three scalar gradient densities.
  have hcV : ContinuousOn (gradNormSq (homExt V))
      ({0}ᶜ : Set (EuclideanSpace ℝ (Fin (d + 1)))) := by
    have h := continuousOn_gradInner hV hV isOpen_compl_singleton
    rwa [funext (fun x => gradInner_self (homExt V) x)] at h
  have hcU : ContinuousOn (gradNormSq (homExt u))
      ({0}ᶜ : Set (EuclideanSpace ℝ (Fin (d + 1)))) := by
    have h := continuousOn_gradInner huext huext isOpen_compl_singleton
    rwa [funext (fun x => gradInner_self (homExt u) x)] at h
  have hcKu : ContinuousOn (gradNormSq (homExt (fun ζ => K (u ζ))))
      ({0}ᶜ : Set (EuclideanSpace ℝ (Fin (d + 1)))) := by
    have h := continuousOn_gradInner hKuext hKuext isOpen_compl_singleton
    rwa [funext (fun x => gradInner_self (homExt (fun ζ => K (u ζ))) x)] at h
  have hcVKu : ContinuousOn (gradInner (homExt V) (homExt (fun ζ => K (u ζ))))
      ({0}ᶜ : Set (EuclideanSpace ℝ (Fin (d + 1)))) :=
    continuousOn_gradInner hV hKuext isOpen_compl_singleton
  -- Restrict the densities to the (compact) sphere subtype, where they are continuous.
  have mem0 : ∀ ξ : sphere (0 : EuclideanSpace ℝ (Fin (d + 1))) 1,
      (↑ξ : EuclideanSpace ℝ (Fin (d + 1))) ∈ ({0}ᶜ : Set (EuclideanSpace ℝ (Fin (d + 1)))) :=
    fun ξ => by simpa using ne_zero_of_mem_unit_sphere ξ
  have cV : Continuous
      (fun ξ : sphere (0 : EuclideanSpace ℝ (Fin (d + 1))) 1 => gradNormSq (homExt V) ↑ξ) :=
    hcV.comp_continuous continuous_subtype_val mem0
  have cU : Continuous
      (fun ξ : sphere (0 : EuclideanSpace ℝ (Fin (d + 1))) 1 => gradNormSq (homExt u) ↑ξ) :=
    hcU.comp_continuous continuous_subtype_val mem0
  have cKu : Continuous (fun ξ : sphere (0 : EuclideanSpace ℝ (Fin (d + 1))) 1 =>
      gradNormSq (homExt (fun ζ => K (u ζ))) ↑ξ) :=
    hcKu.comp_continuous continuous_subtype_val mem0
  have cVKu : Continuous (fun ξ : sphere (0 : EuclideanSpace ℝ (Fin (d + 1))) 1 =>
      gradInner (homExt V) (homExt (fun ζ => K (u ζ))) ↑ξ) :=
    hcVKu.comp_continuous continuous_subtype_val mem0
  -- The raw fields restricted to the sphere are continuous (`continuous_sphere_restrict`).
  have cVfield : Continuous
      (fun ξ : sphere (0 : EuclideanSpace ℝ (Fin (d + 1))) 1 => V ↑ξ) :=
    continuous_sphere_restrict hV.continuousOn
  have cUfield : Continuous
      (fun ξ : sphere (0 : EuclideanSpace ℝ (Fin (d + 1))) 1 => u ↑ξ) :=
    continuous_sphere_restrict huext.continuousOn
  have cKufield : Continuous
      (fun ξ : sphere (0 : EuclideanSpace ℝ (Fin (d + 1))) 1 => K (u ↑ξ)) :=
    K.continuous.comp cUfield
  have cVnorm : Continuous
      (fun ξ : sphere (0 : EuclideanSpace ℝ (Fin (d + 1))) 1 => ‖V ↑ξ‖ ^ 2) :=
    cVfield.norm.pow 2
  have cKunorm : Continuous
      (fun ξ : sphere (0 : EuclideanSpace ℝ (Fin (d + 1))) 1 => ‖K (u ↑ξ)‖ ^ 2) :=
    cKufield.norm.pow 2
  have cInner : Continuous
      (fun ξ : sphere (0 : EuclideanSpace ℝ (Fin (d + 1))) 1 => (⟪V ↑ξ, K (u ↑ξ)⟫ : ℝ)) :=
    cVfield.inner cKufield
  -- Integrability of the three densities (continuous on a finite measure space).
  have iV : Integrable (fun ξ : sphere (0 : EuclideanSpace ℝ (Fin (d + 1))) 1 =>
      gradNormSq (homExt V) ↑ξ + (0 - gradNormSq (homExt u) ↑ξ) * ‖V ↑ξ‖ ^ 2)
      (sphereMeasure (EuclideanSpace ℝ (Fin (d + 1)))) :=
    integrable_sphere_of_continuous d _ (cV.add ((continuous_const.sub cU).mul cVnorm))
  have iKu : Integrable (fun ξ : sphere (0 : EuclideanSpace ℝ (Fin (d + 1))) 1 =>
      gradNormSq (homExt (fun ζ => K (u ζ))) ↑ξ
        + (0 - gradNormSq (homExt u) ↑ξ) * ‖K (u ↑ξ)‖ ^ 2)
      (sphereMeasure (EuclideanSpace ℝ (Fin (d + 1)))) :=
    integrable_sphere_of_continuous d _ (cKu.add ((continuous_const.sub cU).mul cKunorm))
  have iC : Integrable (fun ξ : sphere (0 : EuclideanSpace ℝ (Fin (d + 1))) 1 =>
      gradInner (homExt V) (homExt (fun ζ => K (u ζ))) ↑ξ
        - gradNormSq (homExt u) ↑ξ * ⟪V ↑ξ, K (u ↑ξ)⟫)
      (sphereMeasure (EuclideanSpace ℝ (Fin (d + 1)))) :=
    integrable_sphere_of_continuous d _ (cVKu.sub (cU.mul cInner))
  -- Unfold the two self-forms on the right (defeq to their integrands with `h = 0`).
  have eV : shiftedJacobiForm 0 u V
      = ∫ ξ, (gradNormSq (homExt V) ↑ξ + (0 - gradNormSq (homExt u) ↑ξ) * ‖V ↑ξ‖ ^ 2)
          ∂(sphereMeasure (EuclideanSpace ℝ (Fin (d + 1)))) := rfl
  have eK : shiftedJacobiForm 0 u (fun ξ => K (u ξ))
      = ∫ ξ, (gradNormSq (homExt (fun ζ => K (u ζ))) ↑ξ
              + (0 - gradNormSq (homExt u) ↑ξ) * ‖K (u ↑ξ)‖ ^ 2)
          ∂(sphereMeasure (EuclideanSpace ℝ (Fin (d + 1)))) := rfl
  -- Expand the difference form pointwise with `gradNormSq_sub` and `norm_sub_sq_real`.
  have eW : shiftedJacobiForm 0 u (fun ξ => V ξ - K (u ξ))
      = ∫ ξ, ((gradNormSq (homExt V) ↑ξ + (0 - gradNormSq (homExt u) ↑ξ) * ‖V ↑ξ‖ ^ 2)
              + (gradNormSq (homExt (fun ζ => K (u ζ))) ↑ξ
                  + (0 - gradNormSq (homExt u) ↑ξ) * ‖K (u ↑ξ)‖ ^ 2)
              - 2 * (gradInner (homExt V) (homExt (fun ζ => K (u ζ))) ↑ξ
                      - gradNormSq (homExt u) ↑ξ * ⟪V ↑ξ, K (u ↑ξ)⟫))
          ∂(sphereMeasure (EuclideanSpace ℝ (Fin (d + 1)))) := by
    have hunfold : shiftedJacobiForm 0 u (fun ξ => V ξ - K (u ξ))
        = ∫ ξ, (gradNormSq (homExt (fun ζ => V ζ - K (u ζ))) ↑ξ
                + (0 - gradNormSq (homExt u) ↑ξ) * ‖V ↑ξ - K (u ↑ξ)‖ ^ 2)
            ∂(sphereMeasure (EuclideanSpace ℝ (Fin (d + 1)))) := rfl
    rw [hunfold]
    refine integral_congr_ae (Filter.Eventually.of_forall (fun ξ => ?_))
    simp only []
    have hx : (↑ξ : EuclideanSpace ℝ (Fin (d + 1))) ≠ 0 := ne_zero_of_mem_unit_sphere ξ
    have hdV : DifferentiableAt ℝ (homExt V) (↑ξ) :=
      (hV.differentiableOn (by simp)).differentiableAt
        (isOpen_compl_singleton.mem_nhds (by simpa using hx))
    have hdKu : DifferentiableAt ℝ (homExt (fun ζ => K (u ζ))) (↑ξ) :=
      (hKuext.differentiableOn (by simp)).differentiableAt
        (isOpen_compl_singleton.mem_nhds (by simpa using hx))
    have hsub : gradNormSq (homExt (fun ζ => V ζ - K (u ζ))) (↑ξ)
        = gradNormSq (homExt V) ↑ξ
          - 2 * gradInner (homExt V) (homExt (fun ζ => K (u ζ))) ↑ξ
          + gradNormSq (homExt (fun ζ => K (u ζ))) ↑ξ :=
      gradNormSq_sub (homExt V) (homExt (fun ζ => K (u ζ))) (↑ξ) hdV hdKu
    rw [hsub, norm_sub_sq_real]
    ring
  -- Combine the three integrals by linearity.
  rw [eW, eV, eK]
  have h1 : ∫ ξ, ((gradNormSq (homExt V) ↑ξ + (0 - gradNormSq (homExt u) ↑ξ) * ‖V ↑ξ‖ ^ 2)
                  + (gradNormSq (homExt (fun ζ => K (u ζ))) ↑ξ
                      + (0 - gradNormSq (homExt u) ↑ξ) * ‖K (u ↑ξ)‖ ^ 2)
                  - 2 * (gradInner (homExt V) (homExt (fun ζ => K (u ζ))) ↑ξ
                          - gradNormSq (homExt u) ↑ξ * ⟪V ↑ξ, K (u ↑ξ)⟫))
            ∂(sphereMeasure (EuclideanSpace ℝ (Fin (d + 1))))
      = (∫ ξ, ((gradNormSq (homExt V) ↑ξ + (0 - gradNormSq (homExt u) ↑ξ) * ‖V ↑ξ‖ ^ 2)
               + (gradNormSq (homExt (fun ζ => K (u ζ))) ↑ξ
                   + (0 - gradNormSq (homExt u) ↑ξ) * ‖K (u ↑ξ)‖ ^ 2))
            ∂(sphereMeasure (EuclideanSpace ℝ (Fin (d + 1)))))
        - ∫ ξ, (2 * (gradInner (homExt V) (homExt (fun ζ => K (u ζ))) ↑ξ
                      - gradNormSq (homExt u) ↑ξ * ⟪V ↑ξ, K (u ↑ξ)⟫))
            ∂(sphereMeasure (EuclideanSpace ℝ (Fin (d + 1)))) :=
    integral_sub (iV.add iKu) (iC.const_mul 2)
  have h2 : ∫ ξ, ((gradNormSq (homExt V) ↑ξ + (0 - gradNormSq (homExt u) ↑ξ) * ‖V ↑ξ‖ ^ 2)
                  + (gradNormSq (homExt (fun ζ => K (u ζ))) ↑ξ
                      + (0 - gradNormSq (homExt u) ↑ξ) * ‖K (u ↑ξ)‖ ^ 2))
            ∂(sphereMeasure (EuclideanSpace ℝ (Fin (d + 1))))
      = (∫ ξ, (gradNormSq (homExt V) ↑ξ + (0 - gradNormSq (homExt u) ↑ξ) * ‖V ↑ξ‖ ^ 2)
            ∂(sphereMeasure (EuclideanSpace ℝ (Fin (d + 1)))))
        + ∫ ξ, (gradNormSq (homExt (fun ζ => K (u ζ))) ↑ξ
                + (0 - gradNormSq (homExt u) ↑ξ) * ‖K (u ↑ξ)‖ ^ 2)
            ∂(sphereMeasure (EuclideanSpace ℝ (Fin (d + 1)))) :=
    integral_add iV iKu
  have h3 : ∫ ξ, (2 * (gradInner (homExt V) (homExt (fun ζ => K (u ζ))) ↑ξ
                        - gradNormSq (homExt u) ↑ξ * ⟪V ↑ξ, K (u ↑ξ)⟫))
            ∂(sphereMeasure (EuclideanSpace ℝ (Fin (d + 1))))
      = 2 * ∫ ξ, (gradInner (homExt V) (homExt (fun ζ => K (u ζ))) ↑ξ
                  - gradNormSq (homExt u) ↑ξ * ⟪V ↑ξ, K (u ↑ξ)⟫)
            ∂(sphereMeasure (EuclideanSpace ℝ (Fin (d + 1)))) :=
    integral_const_mul 2 _
  rw [h1, h2, h3]

/-- The polarized Jacobi form against `K ∘ u` vanishes for every smooth `W` (harmonic `u`):
`∫ (⟨∇W, ∇(K u)⟩ - |∇u|² ⟪W, K u⟫) = 0`. -/
theorem jacobiForm_zero_CLM_bilin_vanish {d k : ℕ}
    (u : EuclideanSpace ℝ (Fin (d + 1)) → EuclideanSpace ℝ (Fin (k + 1)))
    (hu : IsSmoothLink d k u) (hharm : IsHarmonicMapOn (homExt u) (sphere 0 1))
    (K : EuclideanSpace ℝ (Fin (k + 1)) →L[ℝ] EuclideanSpace ℝ (Fin (k + 1)))
    (W : EuclideanSpace ℝ (Fin (d + 1)) → EuclideanSpace ℝ (Fin (k + 1)))
    (hW : ContDiffOn ℝ ∞ (homExt W) ({0}ᶜ : Set (EuclideanSpace ℝ (Fin (d + 1))))) :
    ∫ ξ, (gradInner (homExt W) (homExt (fun ζ => K (u ζ))) ξ
          - gradNormSq (homExt u) ξ * ⟪W ξ, K (u ξ)⟫)
        ∂(sphereMeasure (EuclideanSpace ℝ (Fin (d + 1)))) = 0 := by
  sorry

/-- `Q(K ∘ u) = 0` for a constant continuous linear map `K` and a harmonic link `u`. -/
theorem shiftedJacobiForm_zero_CLM_comp_self {d k : ℕ}
    (u : EuclideanSpace ℝ (Fin (d + 1)) → EuclideanSpace ℝ (Fin (k + 1)))
    (hu : IsSmoothLink d k u) (hharm : IsHarmonicMapOn (homExt u) (sphere 0 1))
    (K : EuclideanSpace ℝ (Fin (k + 1)) →L[ℝ] EuclideanSpace ℝ (Fin (k + 1))) :
    shiftedJacobiForm 0 u (fun ξ => K (u ξ)) = 0 := by
  sorry

/-- Jacobi-form invariance: for a smooth harmonic link `u`, a constant continuous linear map `K`
and a smooth field `V`, `Q(V - K ∘ u) = Q(V)` (`Q(K u, ·) = 0` since `-Δ(K u) = |∇u|² K u`). -/
theorem shiftedJacobiForm_zero_sub_CLM_comp {d k : ℕ}
    (u : EuclideanSpace ℝ (Fin (d + 1)) → EuclideanSpace ℝ (Fin (k + 1)))
    (hu : IsSmoothLink d k u) (hharm : IsHarmonicMapOn (homExt u) (sphere 0 1))
    (K : EuclideanSpace ℝ (Fin (k + 1)) →L[ℝ] EuclideanSpace ℝ (Fin (k + 1)))
    (V : EuclideanSpace ℝ (Fin (d + 1)) → EuclideanSpace ℝ (Fin (k + 1)))
    (hV : ContDiffOn ℝ ∞ (homExt V) ({0}ᶜ : Set (EuclideanSpace ℝ (Fin (d + 1))))) :
    shiftedJacobiForm 0 u (fun ξ => V ξ - K (u ξ)) = shiftedJacobiForm 0 u V := by
  rw [shiftedJacobiForm_zero_sub_CLM_expand u hu K V hV,
    jacobiForm_zero_CLM_bilin_vanish u hu hharm K V hV,
    shiftedJacobiForm_zero_CLM_comp_self u hu hharm K]
  ring

end HarmonicMap
