module

public import HarmonicMap.Defs.JacobiBilin
public import HarmonicMap.Link.JacobiForm
public import Mathlib.Algebra.QuadraticDiscriminant

/-!
# Cauchy–Schwarz for the Jacobi form

For a stable link the form `H` is nonnegative on tangent fields, so
`(∑ H(Vᵢ, Wᵢ))² ≤ (∑ H(Vᵢ)) (∑ H(Wᵢ))` for finite families of tangent fields. `main.tex` `pr:low`
(line 424) uses it for the columns of matrices of fields (`main.tex` lines 291–294: forms are summed
over columns).
-/

open MeasureTheory Metric
open scoped ContDiff RealInnerProductSpace

@[expose] public section

namespace HarmonicMap

/-- The diagonal of the polarized form is the shifted Jacobi form. -/
theorem shiftedJacobiBilin_self {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasureSpace E] {F : Type*} [NormedAddCommGroup F]
    [InnerProductSpace ℝ F] (h : ℝ) (u V : E → F) :
    shiftedJacobiBilin h u V V = shiftedJacobiForm h u V := by
  simp only [shiftedJacobiBilin, shiftedJacobiForm, gradInner_self, real_inner_self_eq_norm_sq]

/-- Pointwise polarization of `gradNormSq` for `f + t • g`. -/
private theorem gradNormSq_add_const_smul {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] {F : Type*} [NormedAddCommGroup F]
    [InnerProductSpace ℝ F] (f g : E → F) (t : ℝ) (x : E)
    (hf : DifferentiableAt ℝ f x) (hg : DifferentiableAt ℝ g x) :
    gradNormSq (fun y => f y + t • g y) x
      = gradNormSq f x + 2 * t * gradInner f g x + t ^ 2 * gradNormSq g x := by
  have hfd : fderiv ℝ (fun y => f y + t • g y) x = fderiv ℝ f x + t • fderiv ℝ g x :=
    (hf.hasFDerivAt.add (hg.hasFDerivAt.const_smul t)).fderiv
  simp only [gradNormSq, gradInner, hfd]
  have hpt : ∀ i, ‖(fderiv ℝ f x + t • fderiv ℝ g x) (stdOrthonormalBasis ℝ E i)‖ ^ 2
      = ‖fderiv ℝ f x (stdOrthonormalBasis ℝ E i)‖ ^ 2
        + 2 * t * ⟪fderiv ℝ f x (stdOrthonormalBasis ℝ E i),
            fderiv ℝ g x (stdOrthonormalBasis ℝ E i)⟫
        + t ^ 2 * ‖fderiv ℝ g x (stdOrthonormalBasis ℝ E i)‖ ^ 2 := by
    intro i
    have happ : (fderiv ℝ f x + t • fderiv ℝ g x) (stdOrthonormalBasis ℝ E i)
        = fderiv ℝ f x (stdOrthonormalBasis ℝ E i)
          + t • fderiv ℝ g x (stdOrthonormalBasis ℝ E i) := rfl
    rw [happ, norm_add_sq_real, real_inner_smul_right, norm_smul, mul_pow,
      Real.norm_eq_abs, sq_abs]
    ring
  rw [Finset.sum_congr rfl (fun i _ => hpt i), Finset.sum_add_distrib, Finset.sum_add_distrib,
    ← Finset.mul_sum, ← Finset.mul_sum]

/-- `H(W + t V) = H(W) + 2 t H(V, W) + t² H(V)` for smooth fields. -/
theorem shiftedJacobiForm_add_smul {d k : ℕ} (h t : ℝ)
    {u V W : EuclideanSpace ℝ (Fin (d + 1)) → EuclideanSpace ℝ (Fin (k + 1))}
    (hu : ContDiffOn ℝ ∞ (homExt u) {0}ᶜ) (hV : ContDiffOn ℝ ∞ (homExt V) {0}ᶜ)
    (hW : ContDiffOn ℝ ∞ (homExt W) {0}ᶜ) :
    shiftedJacobiForm h u (fun ξ => W ξ + t • V ξ)
      = shiftedJacobiForm h u W + 2 * t * shiftedJacobiBilin h u V W
        + t ^ 2 * shiftedJacobiForm h u V := by
  -- Continuity off the origin of the gradient densities (via `gradInner_self`).
  have hcW : ContinuousOn (gradNormSq (homExt W))
      ({0}ᶜ : Set (EuclideanSpace ℝ (Fin (d + 1)))) := by
    have hg := continuousOn_gradInner hW hW isOpen_compl_singleton
    rwa [funext (fun x => gradInner_self (homExt W) x)] at hg
  have hcV : ContinuousOn (gradNormSq (homExt V))
      ({0}ᶜ : Set (EuclideanSpace ℝ (Fin (d + 1)))) := by
    have hg := continuousOn_gradInner hV hV isOpen_compl_singleton
    rwa [funext (fun x => gradInner_self (homExt V) x)] at hg
  have hcU : ContinuousOn (gradNormSq (homExt u))
      ({0}ᶜ : Set (EuclideanSpace ℝ (Fin (d + 1)))) := by
    have hg := continuousOn_gradInner hu hu isOpen_compl_singleton
    rwa [funext (fun x => gradInner_self (homExt u) x)] at hg
  have hcVW : ContinuousOn (gradInner (homExt V) (homExt W))
      ({0}ᶜ : Set (EuclideanSpace ℝ (Fin (d + 1)))) :=
    continuousOn_gradInner hV hW isOpen_compl_singleton
  have mem0 : ∀ ξ : sphere (0 : EuclideanSpace ℝ (Fin (d + 1))) 1,
      (↑ξ : EuclideanSpace ℝ (Fin (d + 1))) ∈ ({0}ᶜ : Set (EuclideanSpace ℝ (Fin (d + 1)))) :=
    fun ξ => by simpa using ne_zero_of_mem_unit_sphere ξ
  have cW : Continuous
      (fun ξ : sphere (0 : EuclideanSpace ℝ (Fin (d + 1))) 1 => gradNormSq (homExt W) ↑ξ) :=
    hcW.comp_continuous continuous_subtype_val mem0
  have cV : Continuous
      (fun ξ : sphere (0 : EuclideanSpace ℝ (Fin (d + 1))) 1 => gradNormSq (homExt V) ↑ξ) :=
    hcV.comp_continuous continuous_subtype_val mem0
  have cU : Continuous
      (fun ξ : sphere (0 : EuclideanSpace ℝ (Fin (d + 1))) 1 => gradNormSq (homExt u) ↑ξ) :=
    hcU.comp_continuous continuous_subtype_val mem0
  have cVW : Continuous (fun ξ : sphere (0 : EuclideanSpace ℝ (Fin (d + 1))) 1 =>
      gradInner (homExt V) (homExt W) ↑ξ) :=
    hcVW.comp_continuous continuous_subtype_val mem0
  have cWfield : Continuous
      (fun ξ : sphere (0 : EuclideanSpace ℝ (Fin (d + 1))) 1 => W ↑ξ) :=
    continuous_sphere_restrict hW.continuousOn
  have cVfield : Continuous
      (fun ξ : sphere (0 : EuclideanSpace ℝ (Fin (d + 1))) 1 => V ↑ξ) :=
    continuous_sphere_restrict hV.continuousOn
  have cWnorm : Continuous
      (fun ξ : sphere (0 : EuclideanSpace ℝ (Fin (d + 1))) 1 => ‖W ↑ξ‖ ^ 2) :=
    cWfield.norm.pow 2
  have cVnorm : Continuous
      (fun ξ : sphere (0 : EuclideanSpace ℝ (Fin (d + 1))) 1 => ‖V ↑ξ‖ ^ 2) :=
    cVfield.norm.pow 2
  have cInner : Continuous
      (fun ξ : sphere (0 : EuclideanSpace ℝ (Fin (d + 1))) 1 => (⟪V ↑ξ, W ↑ξ⟫ : ℝ)) :=
    cVfield.inner cWfield
  -- Integrability of the three integrands over the finite sphere measure.
  have iW : Integrable (fun ξ : sphere (0 : EuclideanSpace ℝ (Fin (d + 1))) 1 =>
      gradNormSq (homExt W) ↑ξ + (h - gradNormSq (homExt u) ↑ξ) * ‖W ↑ξ‖ ^ 2)
      (sphereMeasure (EuclideanSpace ℝ (Fin (d + 1)))) :=
    integrable_sphere_of_continuous d _ (cW.add ((continuous_const.sub cU).mul cWnorm))
  have iB : Integrable (fun ξ : sphere (0 : EuclideanSpace ℝ (Fin (d + 1))) 1 =>
      gradInner (homExt V) (homExt W) ↑ξ + (h - gradNormSq (homExt u) ↑ξ) * ⟪V ↑ξ, W ↑ξ⟫)
      (sphereMeasure (EuclideanSpace ℝ (Fin (d + 1)))) :=
    integrable_sphere_of_continuous d _ (cVW.add ((continuous_const.sub cU).mul cInner))
  have iV : Integrable (fun ξ : sphere (0 : EuclideanSpace ℝ (Fin (d + 1))) 1 =>
      gradNormSq (homExt V) ↑ξ + (h - gradNormSq (homExt u) ↑ξ) * ‖V ↑ξ‖ ^ 2)
      (sphereMeasure (EuclideanSpace ℝ (Fin (d + 1)))) :=
    integrable_sphere_of_continuous d _ (cV.add ((continuous_const.sub cU).mul cVnorm))
  -- Unfold the three forms as integrals (defeq to their integrands).
  have eW : shiftedJacobiForm h u W
      = ∫ ξ, (gradNormSq (homExt W) ↑ξ + (h - gradNormSq (homExt u) ↑ξ) * ‖W ↑ξ‖ ^ 2)
          ∂(sphereMeasure (EuclideanSpace ℝ (Fin (d + 1)))) := rfl
  have eV : shiftedJacobiForm h u V
      = ∫ ξ, (gradNormSq (homExt V) ↑ξ + (h - gradNormSq (homExt u) ↑ξ) * ‖V ↑ξ‖ ^ 2)
          ∂(sphereMeasure (EuclideanSpace ℝ (Fin (d + 1)))) := rfl
  have eB : shiftedJacobiBilin h u V W
      = ∫ ξ, (gradInner (homExt V) (homExt W) ↑ξ + (h - gradNormSq (homExt u) ↑ξ) * ⟪V ↑ξ, W ↑ξ⟫)
          ∂(sphereMeasure (EuclideanSpace ℝ (Fin (d + 1)))) := rfl
  -- Expand the LHS form pointwise with `gradNormSq_add_const_smul` and `norm_add_sq_real`.
  have eP : shiftedJacobiForm h u (fun ξ => W ξ + t • V ξ)
      = ∫ ξ, ((gradNormSq (homExt W) ↑ξ + (h - gradNormSq (homExt u) ↑ξ) * ‖W ↑ξ‖ ^ 2)
              + 2 * t * (gradInner (homExt V) (homExt W) ↑ξ
                  + (h - gradNormSq (homExt u) ↑ξ) * ⟪V ↑ξ, W ↑ξ⟫)
              + t ^ 2 * (gradNormSq (homExt V) ↑ξ
                  + (h - gradNormSq (homExt u) ↑ξ) * ‖V ↑ξ‖ ^ 2))
          ∂(sphereMeasure (EuclideanSpace ℝ (Fin (d + 1)))) := by
    have hunfold : shiftedJacobiForm h u (fun ξ => W ξ + t • V ξ)
        = ∫ ξ, (gradNormSq (homExt (fun ζ => W ζ + t • V ζ)) ↑ξ
                + (h - gradNormSq (homExt u) ↑ξ) * ‖W ↑ξ + t • V ↑ξ‖ ^ 2)
            ∂(sphereMeasure (EuclideanSpace ℝ (Fin (d + 1)))) := rfl
    rw [hunfold]
    refine integral_congr_ae (Filter.Eventually.of_forall (fun ξ => ?_))
    simp only []
    have hx : (↑ξ : EuclideanSpace ℝ (Fin (d + 1))) ≠ 0 := ne_zero_of_mem_unit_sphere ξ
    have hdW : DifferentiableAt ℝ (homExt W) (↑ξ) :=
      (hW.differentiableOn (by simp)).differentiableAt
        (isOpen_compl_singleton.mem_nhds (by simpa using hx))
    have hdV : DifferentiableAt ℝ (homExt V) (↑ξ) :=
      (hV.differentiableOn (by simp)).differentiableAt
        (isOpen_compl_singleton.mem_nhds (by simpa using hx))
    have hadd : gradNormSq (homExt (fun ζ => W ζ + t • V ζ)) (↑ξ)
        = gradNormSq (homExt W) ↑ξ + 2 * t * gradInner (homExt W) (homExt V) ↑ξ
          + t ^ 2 * gradNormSq (homExt V) ↑ξ :=
      gradNormSq_add_const_smul (homExt W) (homExt V) t (↑ξ) hdW hdV
    rw [hadd, gradInner_comm (homExt W) (homExt V), norm_add_sq_real, real_inner_smul_right,
      real_inner_comm (V ↑ξ) (W ↑ξ), norm_smul, mul_pow, Real.norm_eq_abs, sq_abs]
    ring
  -- Combine the three integrals by linearity.
  have h1 : (∫ ξ, ((gradNormSq (homExt W) ↑ξ + (h - gradNormSq (homExt u) ↑ξ) * ‖W ↑ξ‖ ^ 2)
              + 2 * t * (gradInner (homExt V) (homExt W) ↑ξ
                  + (h - gradNormSq (homExt u) ↑ξ) * ⟪V ↑ξ, W ↑ξ⟫)
              + t ^ 2 * (gradNormSq (homExt V) ↑ξ
                  + (h - gradNormSq (homExt u) ↑ξ) * ‖V ↑ξ‖ ^ 2))
          ∂(sphereMeasure (EuclideanSpace ℝ (Fin (d + 1)))))
      = (∫ ξ, ((gradNormSq (homExt W) ↑ξ + (h - gradNormSq (homExt u) ↑ξ) * ‖W ↑ξ‖ ^ 2)
              + 2 * t * (gradInner (homExt V) (homExt W) ↑ξ
                  + (h - gradNormSq (homExt u) ↑ξ) * ⟪V ↑ξ, W ↑ξ⟫))
          ∂(sphereMeasure (EuclideanSpace ℝ (Fin (d + 1)))))
        + ∫ ξ, (t ^ 2 * (gradNormSq (homExt V) ↑ξ
                  + (h - gradNormSq (homExt u) ↑ξ) * ‖V ↑ξ‖ ^ 2))
          ∂(sphereMeasure (EuclideanSpace ℝ (Fin (d + 1)))) :=
    integral_add (iW.add (iB.const_mul (2 * t))) (iV.const_mul (t ^ 2))
  have h2 : (∫ ξ, ((gradNormSq (homExt W) ↑ξ + (h - gradNormSq (homExt u) ↑ξ) * ‖W ↑ξ‖ ^ 2)
              + 2 * t * (gradInner (homExt V) (homExt W) ↑ξ
                  + (h - gradNormSq (homExt u) ↑ξ) * ⟪V ↑ξ, W ↑ξ⟫))
          ∂(sphereMeasure (EuclideanSpace ℝ (Fin (d + 1)))))
      = (∫ ξ, (gradNormSq (homExt W) ↑ξ + (h - gradNormSq (homExt u) ↑ξ) * ‖W ↑ξ‖ ^ 2)
          ∂(sphereMeasure (EuclideanSpace ℝ (Fin (d + 1)))))
        + ∫ ξ, (2 * t * (gradInner (homExt V) (homExt W) ↑ξ
                  + (h - gradNormSq (homExt u) ↑ξ) * ⟪V ↑ξ, W ↑ξ⟫))
          ∂(sphereMeasure (EuclideanSpace ℝ (Fin (d + 1)))) :=
    integral_add iW (iB.const_mul (2 * t))
  have h3 : (∫ ξ, (2 * t * (gradInner (homExt V) (homExt W) ↑ξ
                  + (h - gradNormSq (homExt u) ↑ξ) * ⟪V ↑ξ, W ↑ξ⟫))
          ∂(sphereMeasure (EuclideanSpace ℝ (Fin (d + 1)))))
      = 2 * t * ∫ ξ, (gradInner (homExt V) (homExt W) ↑ξ
                  + (h - gradNormSq (homExt u) ↑ξ) * ⟪V ↑ξ, W ↑ξ⟫)
          ∂(sphereMeasure (EuclideanSpace ℝ (Fin (d + 1)))) :=
    integral_const_mul (2 * t) _
  have h4 : (∫ ξ, (t ^ 2 * (gradNormSq (homExt V) ↑ξ
                  + (h - gradNormSq (homExt u) ↑ξ) * ‖V ↑ξ‖ ^ 2))
          ∂(sphereMeasure (EuclideanSpace ℝ (Fin (d + 1)))))
      = t ^ 2 * ∫ ξ, (gradNormSq (homExt V) ↑ξ
                  + (h - gradNormSq (homExt u) ↑ξ) * ‖V ↑ξ‖ ^ 2)
          ∂(sphereMeasure (EuclideanSpace ℝ (Fin (d + 1)))) :=
    integral_const_mul (t ^ 2) _
  rw [eP, eW, eB, eV, h1, h2, h3, h4]

/-- Cauchy–Schwarz for finite families of tangent fields, at any shift `h` for which the form
`shiftedJacobiForm h u` is nonnegative on tangent fields. For a stable link this applies with
`h = hShift d` (`IsStableLink.stable`). -/
theorem sq_sum_shiftedJacobiBilin_le {d k : ℕ} {ι : Type*} [Fintype ι] {h : ℝ}
    {u : EuclideanSpace ℝ (Fin (d + 1)) → EuclideanSpace ℝ (Fin (k + 1))}
    (hu : ContDiffOn ℝ ∞ (homExt u) {0}ᶜ)
    (hnonneg : ∀ W, IsLinkVariation u W → 0 ≤ shiftedJacobiForm h u W)
    {V W : ι → EuclideanSpace ℝ (Fin (d + 1)) → EuclideanSpace ℝ (Fin (k + 1))}
    (hV : ∀ i, IsLinkVariation u (V i)) (hW : ∀ i, IsLinkVariation u (W i)) :
    (∑ i, shiftedJacobiBilin h u (V i) (W i)) ^ 2
      ≤ (∑ i, shiftedJacobiForm h u (V i)) * ∑ i, shiftedJacobiForm h u (W i) := by
  have key : ∀ t : ℝ, 0 ≤ (∑ i, shiftedJacobiForm h u (V i)) * (t * t)
      + (2 * ∑ i, shiftedJacobiBilin h u (V i) (W i)) * t
      + ∑ i, shiftedJacobiForm h u (W i) := fun t => by
    have h1 : 0 ≤ ∑ i, shiftedJacobiForm h u (fun ξ => W i ξ + t • V i ξ) :=
      Finset.sum_nonneg fun i _ => hnonneg _
        ⟨(hW i).1.add ((hV i).1.const_smul t), fun ξ hξ => by
          rw [inner_add_right, real_inner_smul_right, (hW i).2 ξ hξ, (hV i).2 ξ hξ]
          ring⟩
    simp only [fun i => shiftedJacobiForm_add_smul h t hu (hV i).1 (hW i).1,
      Finset.sum_add_distrib, ← Finset.mul_sum] at h1
    linarith
  have hd := discrim_le_zero key
  unfold discrim at hd
  nlinarith

end HarmonicMap
