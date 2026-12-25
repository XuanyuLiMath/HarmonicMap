module

public import P2.DirStep
public import HarmonicMap.Sphere.Green
public import HarmonicMap.Link.HomExtHessian

open MeasureTheory Metric
open scoped RealInnerProductSpace ContDiff

@[expose] public section

namespace HarmonicMap

local notation "𝔼 " n:max => EuclideanSpace ℝ (Fin (n + 1))
local notation "𝓛 " n:max => Lp ℝ 2 (sphereMeasure (EuclideanSpace ℝ (Fin (n + 1))))

/-- **E1.** The Leibniz product rule for the Dirichlet pairing on the sphere. -/
theorem gradInner_mul_left_sphere {d : ℕ} {f g h : (𝔼 d) → ℝ}
    (hf : ContDiffOn ℝ ∞ (homExt f) {0}ᶜ) (hg : ContDiffOn ℝ ∞ (homExt g) {0}ᶜ)
    {ξ : 𝔼 d} (hξ : ξ ∈ sphere (0 : 𝔼 d) 1) :
    gradInner (homExt fun ζ => f ζ * g ζ) (homExt h) ξ
      = f ξ * gradInner (homExt g) (homExt h) ξ + g ξ * gradInner (homExt f) (homExt h) ξ := by
  have hξn : ‖ξ‖ = 1 := mem_sphere_zero_iff_norm.mp hξ
  have hξ0 : ξ ≠ 0 := by rintro rfl; simp at hξn
  have hmem : ({0}ᶜ : Set (𝔼 d)) ∈ nhds ξ := isOpen_compl_singleton.mem_nhds hξ0
  have hfd : DifferentiableAt ℝ (homExt f) ξ :=
    (hf.contDiffAt hmem).differentiableAt (by norm_num)
  have hgd : DifferentiableAt ℝ (homExt g) ξ :=
    (hg.contDiffAt hmem).differentiableAt (by norm_num)
  have hfξ : homExt f ξ = f ξ := by simp only [homExt, hξn, inv_one, one_smul]
  have hgξ : homExt g ξ = g ξ := by simp only [homExt, hξn, inv_one, one_smul]
  have hprod : (homExt fun ζ => f ζ * g ζ) = fun x => homExt f x * homExt g x := rfl
  simp only [gradInner, hprod]
  rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [fderiv_fun_mul hfd hgd]
  simp only [add_apply, smul_apply, smul_eq_mul, hfξ, hgξ, RCLike.inner_apply, conj_trivial]
  ring

/-- **E4.** The one-form Bessel inequality: a smooth gradient is the best linear fit of a
one-form. -/
theorem one_form_bessel {d : ℕ} {om : Fin (d + 1) → (𝔼 d) → ℝ} {y : (𝔼 d) → ℝ}
    (hom : ∀ i, ContinuousOn (om i) {0}ᶜ) (hy : ContDiffOn ℝ ∞ (homExt y) {0}ᶜ) :
    2 * (∫ ξ, ∑ i, om i ξ * fderiv ℝ (homExt y) ξ (EuclideanSpace.single i 1)
          ∂(sphereMeasure (𝔼 d)))
        - ∫ ξ, gradNormSq (homExt y) ξ ∂(sphereMeasure (𝔼 d))
      ≤ ∫ ξ, ∑ i, om i ξ ^ 2 ∂(sphereMeasure (𝔼 d)) := by
  set μ := sphereMeasure (𝔼 d) with hμ
  have hyD : ∀ i, ContinuousOn (fun ξ => fderiv ℝ (homExt y) ξ (EuclideanSpace.single i 1))
      {0}ᶜ := fun i =>
    (hy.continuousOn_fderiv_of_isOpen isOpen_compl_singleton (by exact_mod_cast le_top)).clm_apply
      continuousOn_const
  -- integrability of the three integrands
  have iCross : Integrable (fun ξ : sphere (0 : 𝔼 d) 1 =>
      ∑ i, om i ξ * fderiv ℝ (homExt y) ξ (EuclideanSpace.single i 1)) μ :=
    integrable_sphere_of_continuousOn d _
      (continuousOn_finsetSum _ fun i _ => (hom i).mul (hyD i))
  have iGrad : Integrable (fun ξ : sphere (0 : 𝔼 d) 1 => gradNormSq (homExt y) ξ) μ :=
    integrable_sphere_of_continuousOn d _ (continuousOn_gradNormSq hy)
  have iOm : Integrable (fun ξ : sphere (0 : 𝔼 d) 1 => ∑ i, om i ξ ^ 2) μ :=
    integrable_sphere_of_continuousOn d _
      (continuousOn_finsetSum _ fun i _ => (hom i).pow 2)
  have hpt : ∀ ξ : sphere (0 : 𝔼 d) 1,
      2 * (∑ i, om i ξ * fderiv ℝ (homExt y) ξ (EuclideanSpace.single i 1))
        - gradNormSq (homExt y) ξ ≤ ∑ i, om i ξ ^ 2 := fun ξ => by
    have hg : gradNormSq (homExt y) (ξ : 𝔼 d)
        = ∑ i, (fderiv ℝ (homExt y) ξ (EuclideanSpace.single i 1)) ^ 2 := by
      rw [gradNormSq_homExt_eq_sum_conformalField']
      exact Finset.sum_congr rfl fun i _ => by
        rw [conformalField, Real.norm_eq_abs, sq_abs]
    rw [hg]
    have hsq : 0 ≤ ∑ i, (om i ξ - fderiv ℝ (homExt y) ξ (EuclideanSpace.single i 1)) ^ 2 :=
      Finset.sum_nonneg fun i _ => sq_nonneg _
    rw [Finset.sum_congr rfl fun i _ => (by ring :
      (om i (ξ : 𝔼 d) - fderiv ℝ (homExt y) ξ (EuclideanSpace.single i 1)) ^ 2
        = om i ξ ^ 2 - 2 * (om i ξ * fderiv ℝ (homExt y) ξ (EuclideanSpace.single i 1))
          + (fderiv ℝ (homExt y) ξ (EuclideanSpace.single i 1)) ^ 2),
      Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum] at hsq
    linarith
  calc 2 * (∫ ξ, ∑ i, om i ξ * fderiv ℝ (homExt y) ξ (EuclideanSpace.single i 1) ∂μ)
        - ∫ ξ, gradNormSq (homExt y) ξ ∂μ
      = ∫ ξ, (2 * (∑ i, om i ξ * fderiv ℝ (homExt y) ξ (EuclideanSpace.single i 1))
          - gradNormSq (homExt y) ξ) ∂μ := by
        rw [integral_sub (iCross.const_mul 2) iGrad, integral_const_mul]
    _ ≤ ∫ ξ, ∑ i, om i ξ ^ 2 ∂μ :=
        integral_mono ((iCross.const_mul 2).sub iGrad) iOm hpt

end HarmonicMap
