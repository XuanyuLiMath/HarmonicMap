module

public import HarmonicMap.Sphere.DirStep
public import HarmonicMap.Sphere.Green
public import HarmonicMap.Link.HomExtHessian

/-!
# The pairing of the gradient of a coordinate with that of a harmonic polynomial

`main.tex` lines 3168–3178. For a smooth function `w` and a harmonic polynomial `P` of degree `l +
1`, `∫ w ⟨∇⟨ξ, a⟩, ∇P⟩` is `(l + 6) ⟨Π_{l+1}(ξ_a Π_l w), P⟩ - (l + 1) ⟨Π_{l+1}(ξ_a Π_{l+2} w), P⟩`.
The proof uses the product rule and three times Green's formula. The file also has Bessel's
inequality for a one-form and one gradient.
-/

open MeasureTheory Metric
open scoped RealInnerProductSpace ContDiff Laplacian

@[expose] public section

namespace HarmonicMap

/-- `ℝ^{n+1}`, the ambient space of `S^n`. -/
local notation "𝔼 " n:max => EuclideanSpace ℝ (Fin (n + 1))

/-- `L²(S^n)`. -/
local notation "𝓛 " n:max => Lp ℝ 2 (sphereMeasure (EuclideanSpace ℝ (Fin (n + 1))))

/-- The Leibniz product rule for the Dirichlet pairing on the sphere. -/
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

/-- Bessel's inequality for a one-form `ω` and one gradient: `2 ∫ ω(∇y) - ∫ |∇y|² ≤ ∫ |ω|²`. -/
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

/-- The Dirichlet pairing with a fixed left field depends only on the right field's sphere
values. -/
theorem gradInner_homExt_congr_right {d : ℕ} {w f g : (𝔼 d) → ℝ}
    (h : ∀ ζ ∈ sphere (0 : 𝔼 d) 1, f ζ = g ζ) {ξ : 𝔼 d} (hξ : ξ ∈ sphere (0 : 𝔼 d) 1) :
    gradInner (homExt w) (homExt f) ξ = gradInner (homExt w) (homExt g) ξ := by
  have hne : ξ ≠ 0 := by rintro rfl; simp at hξ
  have hev : homExt f =ᶠ[nhds ξ] homExt g := by
    filter_upwards [isOpen_compl_singleton.mem_nhds hne] with x hx
    refine h _ ?_
    rw [mem_sphere_zero_iff_norm, norm_smul, norm_inv, norm_norm,
      inv_mul_cancel₀ (norm_ne_zero_iff.mpr hx)]
  simp only [gradInner, hev.fderiv_eq]

/-- Additivity of the Dirichlet pairing in the right field. -/
theorem gradInner_homExt_add_right {d : ℕ} {w f g : (𝔼 d) → ℝ}
    (hf : ContDiffOn ℝ ∞ (homExt f) {0}ᶜ) (hg : ContDiffOn ℝ ∞ (homExt g) {0}ᶜ)
    {ξ : 𝔼 d} (hξ : ξ ∈ sphere (0 : 𝔼 d) 1) :
    gradInner (homExt w) (homExt fun x => f x + g x) ξ
      = gradInner (homExt w) (homExt f) ξ + gradInner (homExt w) (homExt g) ξ := by
  have hne : ξ ≠ 0 := by rintro rfl; simp at hξ
  have hmem : ({0}ᶜ : Set (𝔼 d)) ∈ nhds ξ := isOpen_compl_singleton.mem_nhds hne
  have hfd : DifferentiableAt ℝ (homExt f) ξ := (hf.contDiffAt hmem).differentiableAt (by norm_num)
  have hgd : DifferentiableAt ℝ (homExt g) ξ := (hg.contDiffAt hmem).differentiableAt (by norm_num)
  have hsum : (homExt fun x => f x + g x) = fun x => homExt f x + homExt g x := rfl
  simp only [gradInner, hsum, fderiv_fun_add hfd hgd]
  rw [← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun i _ => by
    simp only [add_apply, RCLike.inner_apply, conj_trivial]; ring

/-- `∫ (A + B - C) = ∫ A + ∫ B - ∫ C` with opaque integrands. -/
private theorem integral_three_combine {α : Type*} [MeasurableSpace α] {ν : Measure α}
    {A B C : α → ℝ} (hA : Integrable A ν) (hB : Integrable B ν) (hC : Integrable C ν) :
    (∫ ξ, (A ξ + B ξ - C ξ) ∂ν) = (∫ ξ, A ξ ∂ν) + (∫ ξ, B ξ ∂ν) - ∫ ξ, C ξ ∂ν := by
  have h1 : (∫ ξ, (A ξ + B ξ - C ξ) ∂ν) = (∫ ξ, (A ξ + B ξ) ∂ν) - ∫ ξ, C ξ ∂ν :=
    integral_sub (hA.add hB) hC
  have h2 : (∫ ξ, (A ξ + B ξ) ∂ν) = (∫ ξ, A ξ ∂ν) + ∫ ξ, B ξ ∂ν := integral_add hA hB
  rw [h1, h2]

/-- Pointwise three-term split of `w ⟨∇f, ∇g⟩` on the sphere via the Leibniz rule. -/
theorem gradInner_product_pointwise {f g w : (𝔼 6) → ℝ}
    (hf : ContDiffOn ℝ ∞ (homExt f) {0}ᶜ) (hg : ContDiffOn ℝ ∞ (homExt g) {0}ᶜ)
    (hw : ContDiffOn ℝ ∞ (homExt w) {0}ᶜ) {ξ : 𝔼 6} (hξ : ξ ∈ sphere (0 : 𝔼 6) 1) :
    w ξ * gradInner (homExt f) (homExt g) ξ
      = (1 / 2 : ℝ) * (gradInner (homExt f) (homExt fun x => w x * g x) ξ
          + gradInner (homExt g) (homExt fun x => w x * f x) ξ
          - gradInner (homExt w) (homExt fun x => f x * g x) ξ) := by
  have c1 := gradInner_mul_left_sphere (f := w) (g := g) (h := f) hw hg hξ
  have c2 := gradInner_mul_left_sphere (f := w) (g := f) (h := g) hw hf hξ
  have c3 := gradInner_mul_left_sphere (f := f) (g := g) (h := w) hf hg hξ
  have s1 : gradInner (homExt g) (homExt f) ξ = gradInner (homExt f) (homExt g) ξ :=
    gradInner_comm _ _ _
  have s2 : gradInner (homExt f) (homExt w) ξ = gradInner (homExt w) (homExt f) ξ :=
    gradInner_comm _ _ _
  have s3 : gradInner (homExt g) (homExt w) ξ = gradInner (homExt w) (homExt g) ξ :=
    gradInner_comm _ _ _
  rw [gradInner_comm (homExt f) (homExt fun x => w x * g x) ξ,
      gradInner_comm (homExt g) (homExt fun x => w x * f x) ξ,
      gradInner_comm (homExt w) (homExt fun x => f x * g x) ξ, c1, c2, c3, s1, s2, s3]
  ring

/-- The Dirichlet density of a product, integrated against a third field, splits into three
symmetric Dirichlet integrals. -/
theorem integral_gradInner_three_split {f g w : (𝔼 6) → ℝ}
    (hf : ContDiffOn ℝ ∞ (homExt f) {0}ᶜ) (hg : ContDiffOn ℝ ∞ (homExt g) {0}ᶜ)
    (hw : ContDiffOn ℝ ∞ (homExt w) {0}ᶜ) :
    (∫ ξ, w ξ * gradInner (homExt f) (homExt g) ξ ∂(sphereMeasure (𝔼 6)))
      = (1 / 2 : ℝ) * ((∫ ξ, gradInner (homExt f) (homExt fun x => w x * g x) ξ
            ∂(sphereMeasure (𝔼 6)))
          + (∫ ξ, gradInner (homExt g) (homExt fun x => w x * f x) ξ ∂(sphereMeasure (𝔼 6)))
          - ∫ ξ, gradInner (homExt w) (homExt fun x => f x * g x) ξ ∂(sphereMeasure (𝔼 6))) := by
  have iT1 : Integrable (fun ξ : sphere (0 : 𝔼 6) 1 =>
      gradInner (homExt f) (homExt fun x => w x * g x) ξ) (sphereMeasure (𝔼 6)) :=
    integrable_sphere_of_continuousOn 6 _
      (continuousOn_gradInner hf (hw.mul hg) isOpen_compl_singleton)
  have iT2 : Integrable (fun ξ : sphere (0 : 𝔼 6) 1 =>
      gradInner (homExt g) (homExt fun x => w x * f x) ξ) (sphereMeasure (𝔼 6)) :=
    integrable_sphere_of_continuousOn 6 _
      (continuousOn_gradInner hg (hw.mul hf) isOpen_compl_singleton)
  have iT3 : Integrable (fun ξ : sphere (0 : 𝔼 6) 1 =>
      gradInner (homExt w) (homExt fun x => f x * g x) ξ) (sphereMeasure (𝔼 6)) :=
    integrable_sphere_of_continuousOn 6 _
      (continuousOn_gradInner hw (hf.mul hg) isOpen_compl_singleton)
  rw [integral_congr_ae (Filter.Eventually.of_forall fun ξ =>
      gradInner_product_pointwise hf hg hw ξ.2), integral_const_mul,
    integral_three_combine iT1 iT2 iT3]

/-- Green's identity for a field that is an eigenfunction of the spherical Laplacian. -/
theorem integral_gradInner_eigen {φ w : (𝔼 6) → ℝ} (hφ : ContDiffOn ℝ ∞ (homExt φ) {0}ᶜ)
    (hw : ContDiffOn ℝ ∞ (homExt w) {0}ᶜ) {c : ℝ}
    (hΔ : ∀ ξ : sphere (0 : 𝔼 6) 1, Δ (homExt φ) (ξ : 𝔼 6) = -c * φ ξ) :
    (∫ ξ, gradInner (homExt φ) (homExt w) ξ ∂(sphereMeasure (𝔼 6)))
      = c * ∫ ξ, φ ξ * w ξ ∂(sphereMeasure (𝔼 6)) := by
  rw [sphere_green_identity 6 φ w hφ hw, ← integral_const_mul, ← integral_neg]
  refine integral_congr_ae (Filter.Eventually.of_forall fun ξ => ?_)
  simp only [RCLike.inner_apply, conj_trivial, hΔ ξ]; ring

/-- The Dirichlet pairing against `w` reduces to two harmonic
polynomial integrals, using the decomposition `⟨·, a⟩ P = G + ‖·‖² Q`. -/
theorem integral_gradInner_reduce {w : (𝔼 6) → ℝ} (hw : ContDiffOn ℝ ∞ (homExt w) {0}ᶜ)
    (a : 𝔼 6) {l : ℕ} {P G Q : MvPolynomial (Fin 7) ℝ} (hP : P.IsHomogeneous (l + 1))
    (hP' : (∑ i, (MvPolynomial.pderiv i) ((MvPolynomial.pderiv i) P)) = 0)
    (hG : G.IsHomogeneous (l + 2))
    (hG' : (∑ i, (MvPolynomial.pderiv i) ((MvPolynomial.pderiv i) G)) = 0)
    (hQ : Q.IsHomogeneous l)
    (hQ' : (∑ i, (MvPolynomial.pderiv i) ((MvPolynomial.pderiv i) Q)) = 0)
    (hGQ : ∀ x : 𝔼 6, (⟪x, a⟫ : ℝ) * MvPolynomial.eval (fun i => x i) P
      = MvPolynomial.eval (fun i => x i) G + ‖x‖ ^ 2 * MvPolynomial.eval (fun i => x i) Q) :
    (∫ ξ, w ξ * gradInner (homExt fun x => (⟪x, a⟫ : ℝ))
        (homExt fun x => MvPolynomial.eval (fun i => x i) P) ξ ∂(sphereMeasure (𝔼 6)))
      = -(((l : ℝ) + 1)) * (∫ ξ, MvPolynomial.eval (fun i => (ξ : 𝔼 6) i) G * w ξ
          ∂(sphereMeasure (𝔼 6)))
        + ((l : ℝ) + 6) * ∫ ξ, MvPolynomial.eval (fun i => (ξ : 𝔼 6) i) Q * w ξ
          ∂(sphereMeasure (𝔼 6)) := by
  classical
  set μ := sphereMeasure (𝔼 6) with hμ
  obtain ⟨vf, hvfd⟩ : ∃ f : (𝔼 6) → ℝ, (fun x => (⟪x, a⟫ : ℝ)) = f := ⟨_, rfl⟩
  obtain ⟨yP, hyPd⟩ : ∃ f : (𝔼 6) → ℝ, (fun x => MvPolynomial.eval (fun i => x i) P) = f := ⟨_, rfl⟩
  rw [hvfd, hyPd]
  have hvfv : ∀ ζ : 𝔼 6, vf ζ = (⟪ζ, a⟫ : ℝ) := fun ζ => (congrFun hvfd ζ).symm
  have hyPv : ∀ ζ : 𝔼 6, yP ζ = MvPolynomial.eval (fun i => ζ i) P :=
    fun ζ => (congrFun hyPd ζ).symm
  have hvinner : (fun x : 𝔼 6 => (⟪x, a⟫ : ℝ)) = fun x : 𝔼 6 => (innerSL ℝ a) x := by
    funext x; rw [innerSL_apply_apply]; exact real_inner_comm a x
  have hvs : ContDiffOn ℝ ∞ (homExt vf) {0}ᶜ := by
    rw [← hvfd, hvinner]
    exact contDiffOn_homExt_of_contDiffOn (innerSL ℝ a).contDiff.contDiffOn
  have hys : ContDiffOn ℝ ∞ (homExt yP) {0}ᶜ := hyPd ▸ contDiffOn_homExt_evalPoly 6 P
  obtain ⟨gG, hgGd⟩ : ∃ f : (𝔼 6) → ℝ, (fun x => MvPolynomial.eval (fun i => x i) G) = f :=
    ⟨_, rfl⟩
  obtain ⟨gQ, hgQd⟩ : ∃ f : (𝔼 6) → ℝ, (fun x => MvPolynomial.eval (fun i => x i) Q) = f :=
    ⟨_, rfl⟩
  have hgGv : ∀ ζ : 𝔼 6, gG ζ = MvPolynomial.eval (fun i => ζ i) G :=
    fun ζ => (congrFun hgGd ζ).symm
  have hgQv : ∀ ζ : 𝔼 6, gQ ζ = MvPolynomial.eval (fun i => ζ i) Q :=
    fun ζ => (congrFun hgQd ζ).symm
  have hgGs : ContDiffOn ℝ ∞ (homExt gG) {0}ᶜ := hgGd ▸ contDiffOn_homExt_evalPoly 6 G
  have hgQs : ContDiffOn ℝ ∞ (homExt gQ) {0}ᶜ := hgQd ▸ contDiffOn_homExt_evalPoly 6 Q
  have hvyGQ : ∀ ζ ∈ sphere (0 : 𝔼 6) 1, vf ζ * yP ζ = gG ζ + gQ ζ := fun ζ hζ => by
    have h := hGQ ζ
    rw [mem_sphere_zero_iff_norm] at hζ
    rw [hvfv, hyPv, hgGv, hgQv, h, hζ]; ring
  have hΔv : ∀ ξ : sphere (0 : 𝔼 6) 1, Δ (homExt vf) (ξ : 𝔼 6) = -6 * vf ξ := fun ξ => by
    rw [← hvfd, hvinner, laplacian_homExt_linear (innerSL ℝ a) (ξ : 𝔼 6) ξ.2,
      finrank_euclideanSpace_fin]
    simp only [innerSL_apply_apply, smul_eq_mul]
    push_cast; ring
  have hΔy : ∀ ξ : sphere (0 : 𝔼 6) 1, Δ (homExt yP) ξ = -(sphericalEigenvalue 6 (l + 1)) * yP ξ :=
    fun ξ => by rw [← hyPd]; exact laplacian_homExt_harmonicPoly 6 (l + 1) P hP hP' ξ ξ.2
  have hΔgG : ∀ ξ : sphere (0 : 𝔼 6) 1,
      Δ (homExt gG) ξ = -(sphericalEigenvalue 6 (l + 2)) * gG ξ := fun ξ => by
    rw [← hgGd]; exact laplacian_homExt_harmonicPoly 6 (l + 2) G hG hG' ξ ξ.2
  have hΔgQ : ∀ ξ : sphere (0 : 𝔼 6) 1, Δ (homExt gQ) ξ = -(sphericalEigenvalue 6 l) * gQ ξ :=
    fun ξ => by rw [← hgQd]; exact laplacian_homExt_harmonicPoly 6 l Q hQ hQ' ξ ξ.2
  have cw : Continuous fun ξ : sphere (0 : 𝔼 6) 1 => w ξ :=
    continuous_sphere_restrict hw.continuousOn
  have cgG : Continuous fun ξ : sphere (0 : 𝔼 6) 1 => gG ξ :=
    continuous_sphere_restrict (hgGd ▸ (contDiffOn_homExt_evalPoly 6 G).continuousOn)
  have cgQ : Continuous fun ξ : sphere (0 : 𝔼 6) 1 => gQ ξ :=
    continuous_sphere_restrict (hgQd ▸ (contDiffOn_homExt_evalPoly 6 Q).continuousOn)
  have igG : Integrable (fun ξ : sphere (0 : 𝔼 6) 1 => gG ξ * w ξ) μ :=
    integrable_sphere_of_continuous 6 _ (cgG.mul cw)
  have igQ : Integrable (fun ξ : sphere (0 : 𝔼 6) 1 => gQ ξ * w ξ) μ :=
    integrable_sphere_of_continuous 6 _ (cgQ.mul cw)
  have iGwG : Integrable (fun ξ : sphere (0 : 𝔼 6) 1 => gradInner (homExt w) (homExt gG) ξ) μ :=
    integrable_sphere_of_continuousOn 6 _ (continuousOn_gradInner hw hgGs isOpen_compl_singleton)
  have iGwQ : Integrable (fun ξ : sphere (0 : 𝔼 6) 1 => gradInner (homExt w) (homExt gQ) ξ) μ :=
    integrable_sphere_of_continuousOn 6 _ (continuousOn_gradInner hw hgQs isOpen_compl_singleton)
  have iGgGw : Integrable (fun ξ : sphere (0 : 𝔼 6) 1 => gradInner (homExt gG) (homExt w) ξ) μ :=
    integrable_sphere_of_continuousOn 6 _ (continuousOn_gradInner hgGs hw isOpen_compl_singleton)
  have iGgQw : Integrable (fun ξ : sphere (0 : 𝔼 6) 1 => gradInner (homExt gQ) (homExt w) ξ) μ :=
    integrable_sphere_of_continuousOn 6 _ (continuousOn_gradInner hgQs hw isOpen_compl_singleton)
  have hT1 : (∫ ξ, gradInner (homExt vf) (homExt fun x => w x * yP x) ξ ∂μ)
      = 6 * ∫ ξ, vf ξ * (w ξ * yP ξ) ∂μ :=
    integral_gradInner_eigen (w := fun x => w x * yP x) hvs (hw.mul hys) hΔv
  have hT2 : (∫ ξ, gradInner (homExt yP) (homExt fun x => w x * vf x) ξ ∂μ)
      = sphericalEigenvalue 6 (l + 1) * ∫ ξ, yP ξ * (w ξ * vf ξ) ∂μ :=
    integral_gradInner_eigen (w := fun x => w x * vf x) hys (hw.mul hvs) hΔy
  have hT3pt : ∀ ξ : sphere (0 : 𝔼 6) 1,
      gradInner (homExt w) (homExt fun x => vf x * yP x) ξ
        = gradInner (homExt gG) (homExt w) ξ + gradInner (homExt gQ) (homExt w) ξ := fun ξ => by
    rw [gradInner_homExt_congr_right (fun ζ hζ => hvyGQ ζ hζ) ξ.2,
      gradInner_homExt_add_right hgGs hgQs ξ.2,
      gradInner_comm (homExt w) (homExt gG) (ξ : 𝔼 6),
      gradInner_comm (homExt w) (homExt gQ) (ξ : 𝔼 6)]
  have hT3 : (∫ ξ, gradInner (homExt w) (homExt fun x => vf x * yP x) ξ ∂μ)
      = sphericalEigenvalue 6 (l + 2) * (∫ ξ, gG ξ * w ξ ∂μ)
        + sphericalEigenvalue 6 l * ∫ ξ, gQ ξ * w ξ ∂μ := by
    rw [integral_congr_ae (Filter.Eventually.of_forall hT3pt), integral_add iGgGw iGgQw,
      integral_gradInner_eigen hgGs hw hΔgG, integral_gradInner_eigen hgQs hw hΔgQ]
  have hsum : (∫ ξ, vf ξ * (w ξ * yP ξ) ∂μ) = (∫ ξ, gG ξ * w ξ ∂μ) + ∫ ξ, gQ ξ * w ξ ∂μ := by
    rw [← integral_add igG igQ]
    refine integral_congr_ae (Filter.Eventually.of_forall fun ξ => ?_)
    linear_combination (w (ξ : 𝔼 6)) * hvyGQ (ξ : 𝔼 6) ξ.2
  have hsum' : (∫ ξ, yP ξ * (w ξ * vf ξ) ∂μ) = (∫ ξ, gG ξ * w ξ ∂μ) + ∫ ξ, gQ ξ * w ξ ∂μ := by
    rw [← integral_add igG igQ]
    refine integral_congr_ae (Filter.Eventually.of_forall fun ξ => ?_)
    linear_combination (w (ξ : 𝔼 6)) * hvyGQ (ξ : 𝔼 6) ξ.2
  have key : (∫ ξ, w ξ * gradInner (homExt vf) (homExt yP) ξ ∂μ)
      = -(((l : ℝ) + 1)) * (∫ ξ, gG ξ * w ξ ∂μ) + ((l : ℝ) + 6) * ∫ ξ, gQ ξ * w ξ ∂μ := by
    rw [integral_gradInner_three_split hvs hys hw, hT1, hT2, hT3, hsum, hsum']
    simp only [sphericalEigenvalue]
    push_cast; ring
  have hcG : (∫ ξ, gG ξ * w ξ ∂μ) = ∫ ξ, MvPolynomial.eval (fun i => (ξ : 𝔼 6) i) G * w ξ ∂μ :=
    integral_congr_ae (Filter.Eventually.of_forall fun ξ => by simp only [hgGv])
  have hcQ : (∫ ξ, gQ ξ * w ξ ∂μ) = ∫ ξ, MvPolynomial.eval (fun i => (ξ : 𝔼 6) i) Q * w ξ ∂μ :=
    integral_congr_ae (Filter.Eventually.of_forall fun ξ => by simp only [hgQv])
  rw [key, hcG, hcQ]

/-- The key identity: pairing `w` against the Dirichlet density of a linear coordinate
and a harmonic polynomial of degree `l + 1` gives the two neighbouring directional steps. -/
theorem integral_mul_gradInner_inner {w : (𝔼 6) → ℝ} (hw : ContDiffOn ℝ ∞ (homExt w) {0}ᶜ)
    (a : 𝔼 6) {l : ℕ} {P : MvPolynomial (Fin 7) ℝ} (hP : P.IsHomogeneous (l + 1))
    (hP' : (∑ i, (MvPolynomial.pderiv i) ((MvPolynomial.pderiv i) P)) = 0)
    {ψ : 𝓛 6} (hψ : ψ ∈ sphericalHarmonic 6 (l + 1))
    (hψP : ψ =ᵐ[sphereMeasure (𝔼 6)] fun ξ => MvPolynomial.eval (fun i => (ξ : 𝔼 6) i) P) :
    ∫ ξ, w ξ * gradInner (homExt fun x => (⟪x, a⟫ : ℝ))
        (homExt fun x => MvPolynomial.eval (fun i => x i) P) ξ ∂(sphereMeasure (𝔼 6))
      = ((l : ℝ) + 6) * ⟪dirStep 6 (l + 1) a (harmonicProj 6 l fun ξ => w ξ), ψ⟫
        - ((l : ℝ) + 1) * ⟪dirStep 6 (l + 1) a (harmonicProj 6 (l + 2) fun ξ => w ξ), ψ⟫ := by
  classical
  obtain ⟨G, Q, hG, hG', hQ, hQ', hGQ⟩ := exists_inner_mul_harmonicPoly a hP hP'
  rw [integral_gradInner_reduce hw a hP hP' hG hG' hQ hQ' hGQ]
  have hwmem : MemLp (fun ξ : sphere (0 : 𝔼 6) 1 => w ξ) 2 (sphereMeasure (𝔼 6)) :=
    memLp_sphere_of_continuousOn_homExt 6 w hw.continuousOn
  obtain ⟨γ, hγm, hγP⟩ := exists_mem_of_harmonicPoly (d := 6) hG hG'
  obtain ⟨θ, hθm, hθP⟩ := exists_mem_of_harmonicPoly (d := 6) hQ hQ'
  have hsm : sphereMul 6 a ψ = γ + θ := by
    refine Lp.ext ?_
    filter_upwards [coeFn_sphereMul 6 a ψ, hψP, Lp.coeFn_add γ θ, hγP, hθP] with ξ h1 h2 h3 h4 h5
    rw [h1, h2, h3, Pi.add_apply, h4, h5]
    have h := hGQ (ξ : 𝔼 6)
    have hξ : ‖(ξ : 𝔼 6)‖ = 1 := mem_sphere_zero_iff_norm.mp ξ.2
    rw [h, hξ]; ring
  have ho1 : (⟪harmonicProj 6 (l + 2) (fun ξ => w ξ), θ⟫ : ℝ) = 0 :=
    sphericalHarmonic_orthogonalFamily 6 (by omega : l + 2 ≠ l)
      ⟨_, harmonicProj_mem 6 (l + 2) _⟩ ⟨θ, hθm⟩
  have ho2 : (⟪harmonicProj 6 l (fun ξ => w ξ), γ⟫ : ℝ) = 0 :=
    sphericalHarmonic_orthogonalFamily 6 (by omega : l ≠ l + 2)
      ⟨_, harmonicProj_mem 6 l _⟩ ⟨γ, hγm⟩
  have hJG : (∫ ξ, MvPolynomial.eval (fun i => (ξ : 𝔼 6) i) G * w ξ ∂(sphereMeasure (𝔼 6)))
      = ⟪dirStep 6 (l + 1) a (harmonicProj 6 (l + 2) fun ξ => w ξ), ψ⟫ := by
    rw [inner_dirStep_left (l + 1) a (harmonicProj 6 (l + 2) fun ξ => w ξ) hψ, hsm,
      inner_add_right, ho1, add_zero, real_inner_comm,
      inner_harmonicProj_eq_integral hγm hγP hwmem]
  have hJQ : (∫ ξ, MvPolynomial.eval (fun i => (ξ : 𝔼 6) i) Q * w ξ ∂(sphereMeasure (𝔼 6)))
      = ⟪dirStep 6 (l + 1) a (harmonicProj 6 l fun ξ => w ξ), ψ⟫ := by
    rw [inner_dirStep_left (l + 1) a (harmonicProj 6 l fun ξ => w ξ) hψ, hsm, inner_add_right,
      ho2, zero_add, real_inner_comm, inner_harmonicProj_eq_integral hθm hθP hwmem]
  rw [hJG, hJQ]; ring

end HarmonicMap
