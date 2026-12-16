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
    [FiniteDimensional ℝ E] [MeasureSpace E] [BorelSpace E] {F : Type*} [NormedAddCommGroup F]
    [InnerProductSpace ℝ F] {U W : E → F} (h : ℝ)
    (hU : ContDiffOn ℝ ∞ (homExt U) ({0}ᶜ : Set E))
    (hW : ContDiffOn ℝ ∞ (homExt W) ({0}ᶜ : Set E)) :
    shiftedJacobiForm h U W = shiftedJacobiForm 0 U W + h * ∫ ξ, ‖W ξ‖ ^ 2 ∂(sphereMeasure E) := by
  -- `sphereMeasure E` is a finite measure (a scalar multiple of the finite `volume.toSphere`),
  -- so continuous integrands over the compact sphere are integrable and the integral is additive.
  have hfin : IsFiniteMeasure (sphereMeasure E) := by
    constructor
    simp only [sphereMeasure, smul_apply, smul_eq_mul]
    -- `(volume.toSphere univ)⁻¹ * volume.toSphere univ ≤ 1 < ⊤` for any total mass in `[0, ⊤]`
    -- (`volume` is an arbitrary `MeasureSpace` measure here, not assumed Haar, so `toSphere` need
    -- not be finite; the normalisation yields the zero measure in the degenerate cases).
    rcases eq_or_ne ((volume : Measure E).toSphere Set.univ) ⊤ with hT | hT
    · rw [hT, ENNReal.inv_top, zero_mul]; exact ENNReal.zero_lt_top
    · rcases eq_or_ne ((volume : Measure E).toSphere Set.univ) 0 with h0 | h0
      · simp [h0]
      · rw [ENNReal.inv_mul_cancel h0 hT]; exact ENNReal.one_lt_top
  -- The unit sphere of a finite-dimensional (hence proper) space is compact.
  have hcompact : CompactSpace (sphere (0 : E) 1) :=
    isCompact_iff_compactSpace.mp (isCompact_sphere 0 1)
  -- Every point of the unit sphere lies off the origin.
  have mem0 : ∀ ξ : sphere (0 : E) 1, (↑ξ : E) ∈ ({0}ᶜ : Set E) :=
    fun ξ => by simpa using ne_zero_of_mem_unit_sphere ξ
  -- Continuity off the origin of the two Dirichlet densities (`continuousOn_gradInner`).
  have hcU : ContinuousOn (gradNormSq (homExt U)) ({0}ᶜ : Set E) := by
    have hg := continuousOn_gradInner hU hU isOpen_compl_singleton
    rwa [funext (fun x => gradInner_self (homExt U) x)] at hg
  have hcW : ContinuousOn (gradNormSq (homExt W)) ({0}ᶜ : Set E) := by
    have hg := continuousOn_gradInner hW hW isOpen_compl_singleton
    rwa [funext (fun x => gradInner_self (homExt W) x)] at hg
  -- Restrict the densities and the field norm to the (compact) sphere subtype.
  have cU : Continuous (fun ξ : sphere (0 : E) 1 => gradNormSq (homExt U) ↑ξ) :=
    hcU.comp_continuous continuous_subtype_val mem0
  have cW : Continuous (fun ξ : sphere (0 : E) 1 => gradNormSq (homExt W) ↑ξ) :=
    hcW.comp_continuous continuous_subtype_val mem0
  have cN : Continuous (fun ξ : sphere (0 : E) 1 => ‖W ↑ξ‖ ^ 2) :=
    (continuous_sphere_restrict hW.continuousOn).norm.pow 2
  -- Integrability of the Jacobi integrand (`h = 0`) and of the shift density.
  have if0 : Integrable (fun ξ : sphere (0 : E) 1 =>
      gradNormSq (homExt W) ↑ξ + (0 - gradNormSq (homExt U) ↑ξ) * ‖W ↑ξ‖ ^ 2) (sphereMeasure E) :=
    (cW.add ((continuous_const.sub cU).mul cN)).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  have ihN : Integrable (fun ξ : sphere (0 : E) 1 => h * ‖W ↑ξ‖ ^ 2) (sphereMeasure E) :=
    (continuous_const.mul cN).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  -- Unfold both forms (defeq to their integrands) and split off the shift term by linearity.
  have eLHS : shiftedJacobiForm h U W
      = ∫ ξ, (gradNormSq (homExt W) ↑ξ + (h - gradNormSq (homExt U) ↑ξ) * ‖W ↑ξ‖ ^ 2)
          ∂(sphereMeasure E) := rfl
  have eRHS : shiftedJacobiForm 0 U W
      = ∫ ξ, (gradNormSq (homExt W) ↑ξ + (0 - gradNormSq (homExt U) ↑ξ) * ‖W ↑ξ‖ ^ 2)
          ∂(sphereMeasure E) := rfl
  rw [eLHS, eRHS]
  have step : (fun ξ : sphere (0 : E) 1 =>
        gradNormSq (homExt W) ↑ξ + (h - gradNormSq (homExt U) ↑ξ) * ‖W ↑ξ‖ ^ 2)
      = (fun ξ : sphere (0 : E) 1 =>
        (gradNormSq (homExt W) ↑ξ + (0 - gradNormSq (homExt U) ↑ξ) * ‖W ↑ξ‖ ^ 2)
          + h * ‖W ↑ξ‖ ^ 2) := by
    funext ξ; ring
  rw [step, integral_add if0 ihN, integral_const_mul]

/-- For a smooth harmonic link `u` and a constant continuous linear map `K`, on the sphere
`Δ (homExt (K ∘ u)) = -|∇u|² • K u` (`homExt (K ∘ u) = K ∘ homExt u` and the harmonic equation). -/
theorem laplacian_homExt_CLM_comp_link {d k : ℕ} {G : Type*} [NormedAddCommGroup G]
    [InnerProductSpace ℝ G]
    (u : EuclideanSpace ℝ (Fin (d + 1)) → EuclideanSpace ℝ (Fin (k + 1)))
    (hu : IsSmoothLink d k u) (hharm : IsHarmonicMapOn (homExt u) (sphere 0 1))
    (K : EuclideanSpace ℝ (Fin (k + 1)) →L[ℝ] G) :
    ∀ ξ ∈ sphere (0 : EuclideanSpace ℝ (Fin (d + 1))) 1,
      Δ (homExt (fun ζ => K (u ζ))) ξ = -(gradNormSq (homExt u) ξ) • K (u ξ) := by
  intro ξ hξ
  -- `ξ` lies on the unit sphere, hence off the origin.
  have hξ1 : ‖ξ‖ = 1 := mem_sphere_zero_iff_norm.mp hξ
  have hξ0 : ξ ≠ 0 := fun h => by rw [h, norm_zero] at hξ1; exact one_ne_zero hξ1.symm
  -- On the unit sphere the degree-0 extension of `u` is `u` itself.
  have hue : homExt u ξ = u ξ := by simp only [homExt, hξ1, inv_one, one_smul]
  -- `homExt u` is `C^∞` off the origin, hence `C^2` at `ξ` (what `laplacian_CLM_comp_left` needs).
  have hcda : ContDiffAt ℝ 2 (homExt u) ξ :=
    (hu.contDiffOn.contDiffAt (isOpen_compl_singleton.mem_nhds (by simpa using hξ0))).of_le
      (by simp)
  -- `homExt (K ∘ u) = K ∘ homExt u` definitionally.
  have hcomp : homExt (fun ζ => K (u ζ)) = ⇑K ∘ homExt u := rfl
  -- The harmonic-map equation at `ξ`, with the sign folded into the scalar.
  have hDu : Δ (homExt u) ξ = (-(gradNormSq (homExt u) ξ)) • homExt u ξ := by
    rw [eq_neg_of_add_eq_zero_left (hharm ξ hξ), neg_smul]
  -- `Δ` commutes with the continuous linear map `K`; then unfold the harmonic equation.
  rw [hcomp, hcda.laplacian_CLM_comp_left, Function.comp_apply, hDu, map_smul, hue]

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
  have hKu : ContDiffOn ℝ ∞ (homExt (fun ζ => K (u ζ)))
      ({0}ᶜ : Set (EuclideanSpace ℝ (Fin (d + 1)))) :=
    contDiffOn_homExt_CLM_comp K hu.contDiffOn
  have hgreen := sphere_green_identity d (fun ζ => K (u ζ)) W hKu hW
  have hlap := laplacian_homExt_CLM_comp_link u hu hharm K
  have hcomm : ∀ x, gradInner (homExt W) (homExt (fun ζ => K (u ζ))) x
      = gradInner (homExt (fun ζ => K (u ζ))) (homExt W) x :=
    fun x => gradInner_comm (homExt W) (homExt (fun ζ => K (u ζ))) x
  -- integrability of the two pieces
  have hAint : Integrable
      (fun ξ : sphere (0 : EuclideanSpace ℝ (Fin (d + 1))) 1 =>
        gradInner (homExt W) (homExt (fun ζ => K (u ζ))) (ξ : _))
      (sphereMeasure (EuclideanSpace ℝ (Fin (d + 1)))) :=
    integrable_sphere_of_continuousOn d _ (continuousOn_gradInner hW hKu isOpen_compl_singleton)
  have hself : ∀ x, gradInner (homExt u) (homExt u) x = gradNormSq (homExt u) x :=
    fun x => gradInner_self (homExt u) x
  have hgncont : Continuous (fun ξ : sphere (0 : EuclideanSpace ℝ (Fin (d + 1))) 1 =>
      gradNormSq (homExt u) (ξ : _)) := by
    have hg := continuousOn_gradInner hu.contDiffOn hu.contDiffOn isOpen_compl_singleton
    have hmem : ∀ ξ : sphere (0 : EuclideanSpace ℝ (Fin (d + 1))) 1,
        (ξ : EuclideanSpace ℝ (Fin (d + 1))) ∈ ({0}ᶜ : Set _) := by
      intro ξ
      have : (ξ : EuclideanSpace ℝ (Fin (d + 1))) ≠ 0 := by
        intro h; have h2 := ξ.2
        rw [mem_sphere_zero_iff_norm, h, norm_zero] at h2; norm_num at h2
      simpa using this
    simpa only [Function.comp_def, hself] using (hg.comp_continuous continuous_subtype_val hmem)
  have hinner : Continuous (fun ξ : sphere (0 : EuclideanSpace ℝ (Fin (d + 1))) 1 =>
      (⟪W (ξ : _), K (u (ξ : _))⟫ : ℝ)) :=
    (continuous_sphere_restrict hW.continuousOn).inner
      (K.continuous.comp (continuous_sphere_restrict hu.contDiffOn.continuousOn))
  have hBint : Integrable
      (fun ξ : sphere (0 : EuclideanSpace ℝ (Fin (d + 1))) 1 =>
        gradNormSq (homExt u) (ξ : _) * ⟪W (ξ : _), K (u (ξ : _))⟫)
      (sphereMeasure (EuclideanSpace ℝ (Fin (d + 1)))) :=
    integrable_sphere_of_continuous d _ (hgncont.mul hinner)
  -- ∫A = ∫B
  have key : ∫ ξ, gradInner (homExt W) (homExt (fun ζ => K (u ζ))) (ξ : _)
        ∂(sphereMeasure (EuclideanSpace ℝ (Fin (d + 1))))
      = ∫ ξ, gradNormSq (homExt u) (ξ : _) * ⟪W (ξ : _), K (u (ξ : _))⟫
        ∂(sphereMeasure (EuclideanSpace ℝ (Fin (d + 1)))) := by
    have e1 : (fun ξ : sphere (0 : EuclideanSpace ℝ (Fin (d + 1))) 1 =>
            gradInner (homExt W) (homExt (fun ζ => K (u ζ))) (ξ : _))
          = (fun ξ : sphere (0 : EuclideanSpace ℝ (Fin (d + 1))) 1 =>
            gradInner (homExt (fun ζ => K (u ζ))) (homExt W) (ξ : _)) :=
      funext (fun ξ => hcomm _)
    rw [e1, hgreen, ← integral_neg]
    refine integral_congr_ae (Filter.Eventually.of_forall (fun ξ => ?_))
    dsimp only
    rw [hlap _ ξ.2, real_inner_smul_left, real_inner_comm (W (ξ : _)) (K (u (ξ : _)))]
    ring
  rw [integral_sub hAint hBint, key, sub_self]

/-- `Q(K ∘ u) = 0` for a constant continuous linear map `K` and a harmonic link `u`. -/
theorem shiftedJacobiForm_zero_CLM_comp_self {d k : ℕ}
    (u : EuclideanSpace ℝ (Fin (d + 1)) → EuclideanSpace ℝ (Fin (k + 1)))
    (hu : IsSmoothLink d k u) (hharm : IsHarmonicMapOn (homExt u) (sphere 0 1))
    (K : EuclideanSpace ℝ (Fin (k + 1)) →L[ℝ] EuclideanSpace ℝ (Fin (k + 1))) :
    shiftedJacobiForm 0 u (fun ξ => K (u ξ)) = 0 := by
  -- Smoothness of the degree-0 extension of `K ∘ u` off the origin.
  have hKu : ContDiffOn ℝ ∞ (homExt (fun ζ => K (u ζ)))
      ({0}ᶜ : Set (EuclideanSpace ℝ (Fin (d + 1)))) :=
    contDiffOn_homExt_CLM_comp K hu.contDiffOn
  -- The polarized Jacobi form against `K ∘ u` vanishes at the test field `W := K ∘ u`.
  have hbilin := jacobiForm_zero_CLM_bilin_vanish u hu hharm K (fun ξ => K (u ξ)) hKu
  -- `shiftedJacobiForm 0 u (K ∘ u)` is defeq (`h = 0`) to its integrand, whose pointwise value
  -- coincides with the bilinear integrand at `W = K ∘ u` (`gradInner_self`, `⟪x,x⟫ = ‖x‖²`).
  have hunfold : shiftedJacobiForm 0 u (fun ξ => K (u ξ))
      = ∫ ξ, (gradNormSq (homExt (fun ζ => K (u ζ))) ↑ξ
              + (0 - gradNormSq (homExt u) ↑ξ) * ‖K (u ↑ξ)‖ ^ 2)
          ∂(sphereMeasure (EuclideanSpace ℝ (Fin (d + 1)))) := rfl
  have key : (∫ ξ, (gradNormSq (homExt (fun ζ => K (u ζ))) ↑ξ
                    + (0 - gradNormSq (homExt u) ↑ξ) * ‖K (u ↑ξ)‖ ^ 2)
                ∂(sphereMeasure (EuclideanSpace ℝ (Fin (d + 1)))))
      = ∫ ξ, (gradInner (homExt (fun ζ => K (u ζ))) (homExt (fun ζ => K (u ζ))) ↑ξ
              - gradNormSq (homExt u) ↑ξ * ⟪K (u ↑ξ), K (u ↑ξ)⟫)
          ∂(sphereMeasure (EuclideanSpace ℝ (Fin (d + 1)))) := by
    refine integral_congr_ae (Filter.Eventually.of_forall (fun ξ => ?_))
    dsimp only
    rw [gradInner_self (homExt (fun ζ => K (u ζ))), real_inner_self_eq_norm_sq]
    ring
  rw [hunfold, key]
  exact hbilin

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
