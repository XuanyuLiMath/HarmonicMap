module

public import HarmonicMap.Analysis.IntegralCauchySchwarz
public import HarmonicMap.Defs.SixSphereExterior
public import HarmonicMap.Link.Array
public import HarmonicMap.Link.HomExtHessian
public import HarmonicMap.LinearAlgebra.TangentialMatrix

/-!
# The stress of a harmonic map against trace-free Hessians

`main.tex` lines 949–957. For a harmonic map `u` on `S^d` and a function `ψ`, the first variation
in the direction `du(∇ψ)` gives `∫ ⟨FᵗF, ∇²ψ⟩ = (1/2) ∫ |∇u|² Δψ` (`integral_gram_hessian_eq`), and
the Bochner identity gives `∫ |∇²ψ|² = ∫ (Δψ)² - (d - 1) ∫ |∇ψ|²`
(`integral_sum_sq_tangentialHessian`). On `S⁶` the Cauchy–Schwarz inequality for the trace-free
parts bounds `∫ |∇u|² Δψ` by the stress (`sq_integral_energy_laplacian_le`). The intrinsic Hessian
of `ψ` is written in the coordinate vectors of `ℝ^{d+1}` as `∂_a ∂_i Ψ + ξ_a ∂_i Ψ + ξ_i ∂_a Ψ`, `Ψ
= homExt ψ`.
-/

open MeasureTheory Metric
open scoped ContDiff Laplacian RealInnerProductSpace

@[expose] public section

namespace HarmonicMap

/-- `ℝ^{n+1}`, the ambient space of `S^n`. -/
local notation "𝔼 " n:max => EuclideanSpace ℝ (Fin (n + 1))

variable {d k : ℕ} {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F]
  {u : (𝔼 d) → 𝔼 k} {ψ : (𝔼 d) → ℝ}

/-- `gradInner` is additive in the second slot over a finite sum of fields. -/
theorem gradInner_homExt_sum {ι : Type*} [Fintype ι] (f : (𝔼 d) → F) {W : ι → (𝔼 d) → F}
    {ξ : 𝔼 d} (hW : ∀ i, DifferentiableAt ℝ (homExt (W i)) ξ) :
    gradInner (homExt f) (homExt (fun ζ => ∑ i, W i ζ)) ξ
      = ∑ i, gradInner (homExt f) (homExt (W i)) ξ := by
  have hsum : homExt (fun ζ => ∑ i, W i ζ) = fun x => ∑ i, homExt (W i) x := rfl
  rw [hsum]
  have hfd : fderiv ℝ (fun x => ∑ i, homExt (W i) x) ξ = ∑ i, fderiv ℝ (homExt (W i)) ξ :=
    fderiv_fun_sum (fun i _ => hW i)
  simp only [gradInner, hfd, sum_apply, inner_sum]
  rw [Finset.sum_comm]

/-- `∑_a ⟨Z_a, D²U(e_a, e_i)⟩ = ½ ∂_i e - ξ_i e`. -/
theorem sum_inner_hessian (hu : ContDiffOn ℝ ∞ (homExt u) {0}ᶜ) {ξ : 𝔼 d}
    (hξ : ξ ∈ sphere 0 1) (i : Fin (d + 1)) :
    ∑ a, ⟪conformalField u (EuclideanSpace.single a 1) ξ,
        fderiv ℝ (fderiv ℝ (homExt u)) ξ (EuclideanSpace.single a 1)
          (EuclideanSpace.single i 1)⟫
      = 1 / 2 * fderiv ℝ (homExt (gradNormSq (homExt u))) ξ (EuclideanSpace.single i 1)
        - ξ i * gradNormSq (homExt u) ξ := by
  have hξn : ‖ξ‖ = 1 := mem_sphere_zero_iff_norm.mp hξ
  have hξ0 : ξ ≠ 0 := fun h => by simp [h] at hξn
  have hopen : ({0}ᶜ : Set (𝔼 d)) ∈ nhds ξ := isOpen_compl_singleton.mem_nhds hξ0
  have hsymm : ∀ v w, fderiv ℝ (fderiv ℝ (homExt u)) ξ v w
      = fderiv ℝ (fderiv ℝ (homExt u)) ξ w v :=
    fun v w => ((hu.contDiffAt hopen).isSymmSndFDerivAt (by simp)).eq v w
  have hg := fderiv_homExt_gradNormSq hu (EuclideanSpace.single i 1) hξ
  have hterm : ∀ j, (⟪conformalField u (EuclideanSpace.single j 1) ξ,
        fderiv ℝ (homExt (conformalField u (EuclideanSpace.single j 1))) ξ
          (EuclideanSpace.single i 1)⟫ : ℝ)
      = ⟪conformalField u (EuclideanSpace.single j 1) ξ,
          fderiv ℝ (fderiv ℝ (homExt u)) ξ (EuclideanSpace.single j 1)
            (EuclideanSpace.single i 1)⟫
        + ξ i * ‖conformalField u (EuclideanSpace.single j 1) ξ‖ ^ 2 := fun j => by
    rw [fderiv_homExt_conformalField hu (EuclideanSpace.single j 1) (EuclideanSpace.single i 1) hξ,
      inner_single_coord, inner_add_right, real_inner_smul_right, real_inner_self_eq_norm_sq,
      hsymm (EuclideanSpace.single i 1) (EuclideanSpace.single j 1)]
  rw [Finset.sum_congr rfl (fun j _ => hterm j), Finset.sum_add_distrib, ← Finset.mul_sum,
    ← gradNormSq_homExt_eq_sum_conformalField] at hg
  linarith [hg]

/-- `∑_a ξ_a ⟨Z_a, Z_i⟩ = 0` (the Gram matrix is tangential in its first index). -/
theorem gram_tangential (hu : ContDiffOn ℝ ∞ (homExt u) {0}ᶜ) {ξ : 𝔼 d}
    (hξ : ξ ∈ sphere 0 1) (i : Fin (d + 1)) :
    ∑ a, ξ a * ⟪conformalField u (EuclideanSpace.single a 1) ξ,
        conformalField u (EuclideanSpace.single i 1) ξ⟫ = 0 := by
  have hξ0 : ξ ≠ 0 := by rintro rfl; simp at hξ
  have h : ∑ a, ξ a * ⟪conformalField u (EuclideanSpace.single a 1) ξ,
        conformalField u (EuclideanSpace.single i 1) ξ⟫
      = ⟪∑ a, ξ a • conformalField u (EuclideanSpace.single a 1) ξ,
          conformalField u (EuclideanSpace.single i 1) ξ⟫ := by
    rw [sum_inner]; exact Finset.sum_congr rfl fun a _ => by rw [real_inner_smul_left]
  rw [h, sum_coord_smul_conformalField, fderiv_homExt_apply_self_eq_zero hu hξ0, inner_zero_left]

/-- `|∇²ψ|² = ∑_i |∇ X_i|² - |∇ψ|²` for the intrinsic Hessian and `X_i = ∂_i Ψ`. -/
theorem sum_sq_tangentialHessian_eq (hψ : ContDiffOn ℝ ∞ (homExt ψ) {0}ᶜ) {ξ : 𝔼 d}
    (hξ : ξ ∈ sphere 0 1) :
    ∑ a, ∑ i, (fderiv ℝ (fderiv ℝ (homExt ψ)) ξ (EuclideanSpace.single a 1)
          (EuclideanSpace.single i 1)
        + ξ a * conformalField ψ (EuclideanSpace.single i 1) ξ
        + ξ i * conformalField ψ (EuclideanSpace.single a 1) ξ) ^ 2
      = (∑ i, gradNormSq (homExt (conformalField ψ (EuclideanSpace.single i 1))) ξ)
        - gradNormSq (homExt ψ) ξ := by
  have hξn : ‖ξ‖ = 1 := mem_sphere_zero_iff_norm.mp hξ
  have hξ0 : ξ ≠ 0 := by rintro rfl; simp at hξn
  have hR1 : ∀ i, gradNormSq (homExt (conformalField ψ (EuclideanSpace.single i 1))) ξ
      = ∑ a, (fderiv ℝ (fderiv ℝ (homExt ψ)) ξ (EuclideanSpace.single a 1)
            (EuclideanSpace.single i 1)
          + ξ a * conformalField ψ (EuclideanSpace.single i 1) ξ) ^ 2 := fun i => by
    rw [gradNormSq_homExt_eq_sum_conformalField']
    refine Finset.sum_congr rfl fun a _ => ?_
    have h := fderiv_homExt_conformalField' hψ (EuclideanSpace.single i 1)
      (EuclideanSpace.single a 1) hξ
    rw [inner_single_coord, smul_eq_mul] at h
    rw [show conformalField (conformalField ψ (EuclideanSpace.single i 1))
          (EuclideanSpace.single a 1) ξ
        = fderiv ℝ (fderiv ℝ (homExt ψ)) ξ (EuclideanSpace.single a 1) (EuclideanSpace.single i 1)
          + ξ a * conformalField ψ (EuclideanSpace.single i 1) ξ from h, Real.norm_eq_abs, sq_abs]
  have hR2 : gradNormSq (homExt ψ) ξ
      = ∑ a, (conformalField ψ (EuclideanSpace.single a 1) ξ) ^ 2 := by
    rw [gradNormSq_homExt_eq_sum_conformalField']
    exact Finset.sum_congr rfl fun a _ => by rw [Real.norm_eq_abs, sq_abs]
  rw [Finset.sum_congr rfl (fun i _ => hR1 i), hR2]
  conv_rhs => rw [Finset.sum_comm]
  have hξsq : ∑ a, ξ a ^ 2 = 1 := by rw [sum_coord_sq, hξn]; norm_num
  have hX0 : ∑ i, ξ i * conformalField ψ (EuclideanSpace.single i 1) ξ = 0 := by
    have h := sum_coord_smul_conformalField ψ ξ
    rw [fderiv_homExt_apply_self_eq_zero hψ hξ0] at h
    simpa only [smul_eq_mul] using h
  exact quad_identity (fun a => ξ a) hξsq
    (fun a i => fderiv ℝ (fderiv ℝ (homExt ψ)) ξ (EuclideanSpace.single a 1)
      (EuclideanSpace.single i 1))
    (fun a => conformalField ψ (EuclideanSpace.single a 1) ξ)
    (fun a => sum_coord_hessian_snd hψ hξ0 a) hX0

/-- The density of the first variation in the direction `X_i Z_i`. -/
theorem gradInner_smul_conformalField (hu : ContDiffOn ℝ ∞ (homExt u) {0}ᶜ)
    (hψ : ContDiffOn ℝ ∞ (homExt ψ) {0}ᶜ) {ξ : 𝔼 d} (hξ : ξ ∈ sphere 0 1) (i : Fin (d + 1)) :
    gradInner (homExt u)
        (homExt (fun ζ => conformalField ψ (EuclideanSpace.single i 1) ζ
          • conformalField u (EuclideanSpace.single i 1) ζ)) ξ
      = (∑ a, fderiv ℝ (fderiv ℝ (homExt ψ)) ξ (EuclideanSpace.single a 1)
          (EuclideanSpace.single i 1)
          * ⟪conformalField u (EuclideanSpace.single a 1) ξ,
              conformalField u (EuclideanSpace.single i 1) ξ⟫)
        + conformalField ψ (EuclideanSpace.single i 1) ξ
          * (1 / 2 * fderiv ℝ (homExt (gradNormSq (homExt u))) ξ (EuclideanSpace.single i 1)
            - ξ i * gradNormSq (homExt u) ξ) := by
  have hξn : ‖ξ‖ = 1 := mem_sphere_zero_iff_norm.mp hξ
  have hξ0 : ξ ≠ 0 := by rintro rfl; simp at hξn
  have hφi : ContDiffOn ℝ ∞ (homExt (conformalField ψ (EuclideanSpace.single i 1))) {0}ᶜ :=
    contDiffOn_homExt_of_contDiffOn (contDiffOn_conformalField hψ _)
  have hYi : ContDiffOn ℝ ∞ (homExt (conformalField u (EuclideanSpace.single i 1))) {0}ᶜ :=
    contDiffOn_homExt_of_contDiffOn (contDiffOn_conformalField hu _)
  have hgi : gradInner (homExt u)
        (homExt (fun ζ => conformalField ψ (EuclideanSpace.single i 1) ζ
          • conformalField u (EuclideanSpace.single i 1) ζ)) ξ
      = ∑ a, ⟪conformalField u (EuclideanSpace.single a 1) ξ,
          fderiv ℝ (homExt (fun ζ => conformalField ψ (EuclideanSpace.single i 1) ζ
            • conformalField u (EuclideanSpace.single i 1) ζ)) ξ
            (EuclideanSpace.single a 1)⟫ := by
    rw [gradInner, sum_inner_apply_orthonormalBasis (stdOrthonormalBasis ℝ (𝔼 d))
      (EuclideanSpace.basisFun (Fin (d + 1)) ℝ) (fderiv ℝ (homExt u) ξ) _]
    exact Finset.sum_congr rfl fun a _ => by rw [EuclideanSpace.basisFun_apply]; rfl
  rw [hgi]
  have hterm : ∀ a, (⟪conformalField u (EuclideanSpace.single a 1) ξ,
        fderiv ℝ (homExt (fun ζ => conformalField ψ (EuclideanSpace.single i 1) ζ
          • conformalField u (EuclideanSpace.single i 1) ζ)) ξ (EuclideanSpace.single a 1)⟫ : ℝ)
      = fderiv ℝ (fderiv ℝ (homExt ψ)) ξ (EuclideanSpace.single a 1) (EuclideanSpace.single i 1)
          * ⟪conformalField u (EuclideanSpace.single a 1) ξ,
              conformalField u (EuclideanSpace.single i 1) ξ⟫
        + 2 * (ξ a * (conformalField ψ (EuclideanSpace.single i 1) ξ
            * ⟪conformalField u (EuclideanSpace.single a 1) ξ,
                conformalField u (EuclideanSpace.single i 1) ξ⟫))
        + conformalField ψ (EuclideanSpace.single i 1) ξ
          * ⟪conformalField u (EuclideanSpace.single a 1) ξ,
              fderiv ℝ (fderiv ℝ (homExt u)) ξ (EuclideanSpace.single a 1)
                (EuclideanSpace.single i 1)⟫ := fun a => by
    rw [fderiv_homExt_smul_field hφi hYi hξ0 (EuclideanSpace.single a 1),
      fderiv_homExt_conformalField' hψ (EuclideanSpace.single i 1) (EuclideanSpace.single a 1) hξ,
      fderiv_homExt_conformalField hu (EuclideanSpace.single i 1) (EuclideanSpace.single a 1) hξ,
      homExt_conformalField_sphere u (EuclideanSpace.single i 1) hξ,
      homExt_conformalField_sphere ψ (EuclideanSpace.single i 1) hξ]
    simp only [inner_single_coord, inner_add_right, real_inner_smul_right, smul_eq_mul]
    ring
  rw [Finset.sum_congr rfl (fun a _ => hterm a), Finset.sum_add_distrib, Finset.sum_add_distrib]
  have e2 : (∑ a, 2 * (ξ a * (conformalField ψ (EuclideanSpace.single i 1) ξ
      * ⟪conformalField u (EuclideanSpace.single a 1) ξ,
          conformalField u (EuclideanSpace.single i 1) ξ⟫))) = 0 := by
    rw [show (fun a => 2 * (ξ a * (conformalField ψ (EuclideanSpace.single i 1) ξ
        * ⟪conformalField u (EuclideanSpace.single a 1) ξ,
            conformalField u (EuclideanSpace.single i 1) ξ⟫)))
      = (fun a => (2 * conformalField ψ (EuclideanSpace.single i 1) ξ)
        * (ξ a * ⟪conformalField u (EuclideanSpace.single a 1) ξ,
            conformalField u (EuclideanSpace.single i 1) ξ⟫)) from funext fun a => by ring]
    rw [← Finset.mul_sum, gram_tangential hu hξ i, mul_zero]
  have e3 : (∑ a, conformalField ψ (EuclideanSpace.single i 1) ξ
      * ⟪conformalField u (EuclideanSpace.single a 1) ξ,
          fderiv ℝ (fderiv ℝ (homExt u)) ξ (EuclideanSpace.single a 1)
            (EuclideanSpace.single i 1)⟫)
      = conformalField ψ (EuclideanSpace.single i 1) ξ
        * (1 / 2 * fderiv ℝ (homExt (gradNormSq (homExt u))) ξ (EuclideanSpace.single i 1)
          - ξ i * gradNormSq (homExt u) ξ) := by
    rw [← Finset.mul_sum, sum_inner_hessian hu hξ i]
  rw [e2, e3, add_zero]

/-- A scalar `gradInner` written in the coordinate frame. -/
theorem gradInner_scalar_eq_sum (f g : (𝔼 d) → ℝ) (ξ : 𝔼 d) :
    gradInner (homExt f) (homExt g) ξ
      = ∑ i, conformalField f (EuclideanSpace.single i 1) ξ
          * fderiv ℝ (homExt g) ξ (EuclideanSpace.single i 1) := by
  rw [gradInner, sum_inner_apply_orthonormalBasis (stdOrthonormalBasis ℝ (𝔼 d))
    (EuclideanSpace.basisFun (Fin (d + 1)) ℝ) (fderiv ℝ (homExt f) ξ) (fderiv ℝ (homExt g) ξ)]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [EuclideanSpace.basisFun_apply]
  simp only [RCLike.inner_apply, conj_trivial, conformalField]
  ring

/-- `∂²(homExt ψ)(v, w)` is continuous off the origin. -/
theorem continuousOn_fderiv_fderiv_apply (hψ : ContDiffOn ℝ ∞ (homExt ψ) {0}ᶜ) (v w : 𝔼 d) :
    ContinuousOn (fun ξ => fderiv ℝ (fderiv ℝ (homExt ψ)) ξ v w) {0}ᶜ := by
  have hDD : ContDiffOn ℝ ∞ (fderiv ℝ (fderiv ℝ (homExt ψ))) {0}ᶜ :=
    ((contDiffOn_infty_iff_fderiv_of_isOpen isOpen_compl_singleton).mp
      (((contDiffOn_infty_iff_fderiv_of_isOpen isOpen_compl_singleton).mp hψ).2)).2
  exact (hDD.continuousOn.clm_apply continuousOn_const).clm_apply continuousOn_const

/-- The density of the first variation in the direction `∑ X_i Z_i = du(∇ψ)`. -/
theorem gradInner_link_comp_gradient (hu : ContDiffOn ℝ ∞ (homExt u) {0}ᶜ)
    (hψ : ContDiffOn ℝ ∞ (homExt ψ) {0}ᶜ) {ξ : 𝔼 d} (hξ : ξ ∈ sphere 0 1) :
    gradInner (homExt u)
        (homExt (fun ζ => ∑ i, conformalField ψ (EuclideanSpace.single i 1) ζ
          • conformalField u (EuclideanSpace.single i 1) ζ)) ξ
      = (∑ a, ∑ i, fderiv ℝ (fderiv ℝ (homExt ψ)) ξ (EuclideanSpace.single a 1)
          (EuclideanSpace.single i 1)
          * ⟪conformalField u (EuclideanSpace.single a 1) ξ,
              conformalField u (EuclideanSpace.single i 1) ξ⟫)
        + 1 / 2 * gradInner (homExt ψ) (homExt (gradNormSq (homExt u))) ξ := by
  have hξn : ‖ξ‖ = 1 := mem_sphere_zero_iff_norm.mp hξ
  have hξ0 : ξ ≠ 0 := by rintro rfl; simp at hξn
  have hW : ∀ i, DifferentiableAt ℝ (homExt (fun ζ =>
      conformalField ψ (EuclideanSpace.single i 1) ζ
        • conformalField u (EuclideanSpace.single i 1) ζ)) ξ := fun i => by
    have hc : ContDiffOn ℝ ∞ (homExt (fun ζ => conformalField ψ (EuclideanSpace.single i 1) ζ
        • conformalField u (EuclideanSpace.single i 1) ζ)) {0}ᶜ :=
      (contDiffOn_homExt_of_contDiffOn (contDiffOn_conformalField hψ _)).smul
        (contDiffOn_homExt_of_contDiffOn (contDiffOn_conformalField hu _))
    exact (hc.contDiffAt (isOpen_compl_singleton.mem_nhds (by simpa using hξ0))).differentiableAt
      (by simp)
  rw [gradInner_homExt_sum u hW,
    Finset.sum_congr rfl (fun i _ => gradInner_smul_conformalField hu hψ hξ i),
    Finset.sum_add_distrib]
  congr 1
  · rw [Finset.sum_comm]
  · have hX0 : ∑ i, ξ i * conformalField ψ (EuclideanSpace.single i 1) ξ = 0 := by
      have h := sum_coord_smul_conformalField ψ ξ
      rw [fderiv_homExt_apply_self_eq_zero hψ hξ0] at h
      simpa only [smul_eq_mul] using h
    rw [gradInner_scalar_eq_sum ψ (gradNormSq (homExt u)), Finset.mul_sum, ← sub_eq_zero,
      ← Finset.sum_sub_distrib]
    rw [show (fun i => conformalField ψ (EuclideanSpace.single i 1) ξ
          * (1 / 2 * fderiv ℝ (homExt (gradNormSq (homExt u))) ξ (EuclideanSpace.single i 1)
            - ξ i * gradNormSq (homExt u) ξ)
          - 1 / 2 * (conformalField ψ (EuclideanSpace.single i 1) ξ
            * fderiv ℝ (homExt (gradNormSq (homExt u))) ξ (EuclideanSpace.single i 1)))
        = (fun i => (-gradNormSq (homExt u) ξ)
            * (ξ i * conformalField ψ (EuclideanSpace.single i 1) ξ))
        from funext fun i => by ring]
    rw [← Finset.mul_sum, hX0, mul_zero]

/-- **The stress identity** `∫ ⟨FᵗF, ∇²ψ⟩ = (1/2) ∫ |∇u|² Δψ` for a harmonic map `u`. -/
theorem integral_gram_hessian_eq (hu : IsSmoothLink d k u)
    (hharm : IsHarmonicMapOn (homExt u) (sphere 0 1)) (hψ : ContDiffOn ℝ ∞ (homExt ψ) {0}ᶜ) :
    ∫ ξ, (∑ a, ∑ i, fderiv ℝ (fderiv ℝ (homExt ψ)) ξ (EuclideanSpace.single a 1)
          (EuclideanSpace.single i 1)
        * ⟪conformalField u (EuclideanSpace.single a 1) ξ,
            conformalField u (EuclideanSpace.single i 1) ξ⟫) ∂(sphereMeasure (𝔼 d))
      = 1 / 2 * ∫ ξ, gradNormSq (homExt u) ξ * Δ (homExt ψ) ξ ∂(sphereMeasure (𝔼 d)) := by
  have hcf : ∀ a : Fin (d + 1), ContinuousOn (conformalField u (EuclideanSpace.single a 1)) {0}ᶜ :=
    fun a => (contDiffOn_conformalField hu.contDiffOn _).continuousOn
  -- integrability of the left-hand density
  have hA_int : Integrable (fun ξ : sphere (0 : 𝔼 d) 1 =>
      ∑ a, ∑ i, fderiv ℝ (fderiv ℝ (homExt ψ)) ξ (EuclideanSpace.single a 1)
          (EuclideanSpace.single i 1)
        * ⟪conformalField u (EuclideanSpace.single a 1) ξ,
            conformalField u (EuclideanSpace.single i 1) ξ⟫) (sphereMeasure (𝔼 d)) :=
    integrable_sphere_of_continuousOn d
      (fun x => ∑ a, ∑ i, fderiv ℝ (fderiv ℝ (homExt ψ)) x (EuclideanSpace.single a 1)
          (EuclideanSpace.single i 1)
        * ⟪conformalField u (EuclideanSpace.single a 1) x,
            conformalField u (EuclideanSpace.single i 1) x⟫)
      (continuousOn_finsetSum _ fun a _ =>
      continuousOn_finsetSum _ fun i _ =>
        (continuousOn_fderiv_fderiv_apply hψ (EuclideanSpace.single a 1)
          (EuclideanSpace.single i 1)).mul ((hcf a).inner (hcf i)))
  have hesmooth : ContDiffOn ℝ ∞ (homExt (gradNormSq (homExt u))) {0}ᶜ :=
    contDiffOn_homExt_of_contDiffOn (contDiffOn_gradNormSq hu.contDiffOn isOpen_compl_singleton)
  have hB_int : Integrable (fun ξ : sphere (0 : 𝔼 d) 1 =>
      gradInner (homExt ψ) (homExt (gradNormSq (homExt u))) ξ) (sphereMeasure (𝔼 d)) :=
    integrable_sphere_of_continuousOn d _
      (continuousOn_gradInner hψ hesmooth isOpen_compl_singleton)
  -- the test field V
  set V : (𝔼 d) → 𝔼 k := fun ζ => ∑ i, conformalField ψ (EuclideanSpace.single i 1) ζ
    • conformalField u (EuclideanSpace.single i 1) ζ with hVdef
  have hVsmooth : ContDiffOn ℝ ∞ (homExt V) {0}ᶜ :=
    ContDiffOn.sum fun i _ =>
      (contDiffOn_homExt_of_contDiffOn (contDiffOn_conformalField hψ _)).smul
        (contDiffOn_homExt_of_contDiffOn (contDiffOn_conformalField hu.contDiffOn _))
  have hVtang : ∀ ξ ∈ sphere (0 : 𝔼 d) 1, (⟪u ξ, V ξ⟫ : ℝ) = 0 := fun ξ hξ => by
    simp only [hVdef, inner_sum, real_inner_smul_right, inner_conformalField_eq_zero hu _ hξ,
      mul_zero, Finset.sum_const_zero]
  have hlink := integral_gradInner_link hu hharm hVsmooth
  have hlink0 : ∫ ξ, gradNormSq (homExt u) ξ * ⟪u ξ, V ξ⟫ ∂(sphereMeasure (𝔼 d)) = 0 := by
    rw [integral_congr_ae (Filter.Eventually.of_forall fun ξ => by
      rw [hVtang ξ ξ.2, mul_zero])]
    exact integral_zero _ _
  rw [hlink0] at hlink
  have hpt : ∫ ξ, gradInner (homExt u) (homExt V) ξ ∂(sphereMeasure (𝔼 d))
      = ∫ ξ, ((∑ a, ∑ i, fderiv ℝ (fderiv ℝ (homExt ψ)) ξ (EuclideanSpace.single a 1)
            (EuclideanSpace.single i 1)
          * ⟪conformalField u (EuclideanSpace.single a 1) ξ,
              conformalField u (EuclideanSpace.single i 1) ξ⟫)
        + 1 / 2 * gradInner (homExt ψ) (homExt (gradNormSq (homExt u))) ξ)
        ∂(sphereMeasure (𝔼 d)) :=
    integral_congr_ae (Filter.Eventually.of_forall fun ξ =>
      gradInner_link_comp_gradient hu.contDiffOn hψ ξ.2)
  rw [hpt, integral_add hA_int (hB_int.const_mul (1 / 2)), integral_const_mul] at hlink
  have hgreen := sphere_green_identity d ψ (gradNormSq (homExt u)) hψ hesmooth
  have hgreen_eq : ∫ ξ, gradInner (homExt ψ) (homExt (gradNormSq (homExt u))) ξ
        ∂(sphereMeasure (𝔼 d))
      = -∫ ξ, gradNormSq (homExt u) ξ * Δ (homExt ψ) ξ ∂(sphereMeasure (𝔼 d)) := by
    rw [hgreen, ← integral_neg, ← integral_neg]
    exact integral_congr_ae (Filter.Eventually.of_forall fun ξ => by
      simp only [RCLike.inner_apply, conj_trivial])
  rw [hgreen_eq] at hlink
  linarith [hlink]

/-- `⟨∇ψ, ∇(ΔΨ)⟩` integrates against the sphere to `-∫ (ΔΨ)²` (Green). -/
theorem integral_gradient_laplacian (hψ : ContDiffOn ℝ ∞ (homExt ψ) {0}ᶜ) :
    ∫ ξ, (∑ i, conformalField ψ (EuclideanSpace.single i 1) (ξ : 𝔼 d)
        * fderiv ℝ (Δ (homExt ψ)) (ξ : 𝔼 d) (EuclideanSpace.single i 1))
        ∂(sphereMeasure (𝔼 d))
      = -∫ ξ, Δ (homExt ψ) (ξ : 𝔼 d) ^ 2 ∂(sphereMeasure (𝔼 d)) := by
  have hLsmooth : ContDiffOn ℝ ∞ (homExt (Δ (homExt ψ))) {0}ᶜ :=
    contDiffOn_homExt_of_contDiffOn (contDiffOn_laplacian hψ isOpen_compl_singleton)
  rw [integral_congr_ae (Filter.Eventually.of_forall fun ξ : sphere (0 : 𝔼 d) 1 =>
      (gradInner_homExt_laplacian hψ ξ.2).symm),
    sphere_green_identity d ψ (Δ (homExt ψ)) hψ hLsmooth, neg_inj]
  exact integral_congr_ae (Filter.Eventually.of_forall fun ξ => by
    simp only [RCLike.inner_apply, conj_trivial]; ring)

/-- `∑_i X_i²` is `|∇ψ|²`. -/
theorem sum_sq_conformalField (ξ : 𝔼 d) :
    (∑ i, conformalField ψ (EuclideanSpace.single i 1) ξ ^ 2) = gradNormSq (homExt ψ) ξ := by
  rw [gradNormSq_homExt_eq_sum_conformalField']
  exact Finset.sum_congr rfl fun i _ => by rw [Real.norm_eq_abs, sq_abs]

/-- **The Bochner identity** `∫ |∇²ψ|² = ∫ (Δψ)² - (d - 1) ∫ |∇ψ|²`. -/
theorem integral_sum_sq_tangentialHessian (hψ : ContDiffOn ℝ ∞ (homExt ψ) {0}ᶜ) :
    ∫ ξ, (∑ a, ∑ i, (fderiv ℝ (fderiv ℝ (homExt ψ)) (ξ : 𝔼 d) (EuclideanSpace.single a 1)
          (EuclideanSpace.single i 1)
        + (ξ : 𝔼 d) a * conformalField ψ (EuclideanSpace.single i 1) (ξ : 𝔼 d)
        + (ξ : 𝔼 d) i * conformalField ψ (EuclideanSpace.single a 1) (ξ : 𝔼 d)) ^ 2)
        ∂(sphereMeasure (𝔼 d))
      = (∫ ξ, Δ (homExt ψ) (ξ : 𝔼 d) ^ 2 ∂(sphereMeasure (𝔼 d)))
        - ((d : ℝ) - 1) * ∫ ξ, gradNormSq (homExt ψ) (ξ : 𝔼 d) ∂(sphereMeasure (𝔼 d)) := by
  have hLsmooth : ContDiffOn ℝ ∞ (Δ (homExt ψ)) {0}ᶜ :=
    contDiffOn_laplacian hψ isOpen_compl_singleton
  have hXc : ∀ i : Fin (d + 1), ContinuousOn (conformalField ψ (EuclideanSpace.single i 1)) {0}ᶜ :=
    fun i => (contDiffOn_conformalField hψ _).continuousOn
  have hFc : ∀ i : Fin (d + 1),
      ContinuousOn (fun ξ => fderiv ℝ (Δ (homExt ψ)) ξ (EuclideanSpace.single i 1)) {0}ᶜ :=
    fun i => (hLsmooth.continuousOn_fderiv_of_isOpen isOpen_compl_singleton
      (by exact_mod_cast le_top)).clm_apply continuousOn_const
  have hXic : ∀ i : Fin (d + 1),
      ContinuousOn (gradNormSq (homExt (conformalField ψ (EuclideanSpace.single i 1)))) {0}ᶜ :=
    fun i => continuousOn_gradNormSq (contDiffOn_homExt_of_contDiffOn
      (contDiffOn_conformalField hψ _))
  have hint_a : ∀ i : Fin (d + 1), Integrable (fun ξ : sphere (0 : 𝔼 d) 1 =>
      conformalField ψ (EuclideanSpace.single i 1) (ξ : 𝔼 d)
        * fderiv ℝ (Δ (homExt ψ)) (ξ : 𝔼 d) (EuclideanSpace.single i 1)) (sphereMeasure (𝔼 d)) :=
    fun i => integrable_sphere_of_continuousOn d _ ((hXc i).mul (hFc i))
  have hint_sq : ∀ i : Fin (d + 1), Integrable (fun ξ : sphere (0 : 𝔼 d) 1 =>
      conformalField ψ (EuclideanSpace.single i 1) (ξ : 𝔼 d) ^ 2) (sphereMeasure (𝔼 d)) :=
    fun i => integrable_sphere_of_continuousOn d _ ((hXc i).pow 2)
  have hint_Xi : ∀ i : Fin (d + 1), Integrable (fun ξ : sphere (0 : 𝔼 d) 1 =>
      gradNormSq (homExt (conformalField ψ (EuclideanSpace.single i 1))) (ξ : 𝔼 d))
      (sphereMeasure (𝔼 d)) := fun i => integrable_sphere_of_continuousOn d _ (hXic i)
  have hint_gradPsi : Integrable (fun ξ : sphere (0 : 𝔼 d) 1 => gradNormSq (homExt ψ) (ξ : 𝔼 d))
      (sphereMeasure (𝔼 d)) :=
    integrable_sphere_of_continuousOn d _ (continuousOn_gradNormSq hψ)
  have hint_Sum : Integrable (fun ξ : sphere (0 : 𝔼 d) 1 =>
      ∑ i, gradNormSq (homExt (conformalField ψ (EuclideanSpace.single i 1))) (ξ : 𝔼 d))
      (sphereMeasure (𝔼 d)) := integrable_finsetSum _ fun i _ => hint_Xi i
  have hi : ∀ i, ∫ ξ, gradNormSq (homExt (conformalField ψ (EuclideanSpace.single i 1))) (ξ : 𝔼 d)
        ∂(sphereMeasure (𝔼 d))
      = -(∫ ξ, conformalField ψ (EuclideanSpace.single i 1) (ξ : 𝔼 d)
            * fderiv ℝ (Δ (homExt ψ)) (ξ : 𝔼 d) (EuclideanSpace.single i 1)
            ∂(sphereMeasure (𝔼 d)))
        - ((d : ℝ) - 2) * ∫ ξ, conformalField ψ (EuclideanSpace.single i 1) (ξ : 𝔼 d) ^ 2
            ∂(sphereMeasure (𝔼 d)) := fun i => by
    have hXsmooth : ContDiffOn ℝ ∞ (homExt (conformalField ψ (EuclideanSpace.single i 1))) {0}ᶜ :=
      contDiffOn_homExt_of_contDiffOn (contDiffOn_conformalField hψ _)
    have hpt : ∀ ξ : sphere (0 : 𝔼 d) 1,
        (⟪Δ (homExt (conformalField ψ (EuclideanSpace.single i 1))) (ξ : 𝔼 d),
            conformalField ψ (EuclideanSpace.single i 1) (ξ : 𝔼 d)⟫ : ℝ)
          = conformalField ψ (EuclideanSpace.single i 1) (ξ : 𝔼 d)
              * fderiv ℝ (Δ (homExt ψ)) (ξ : 𝔼 d) (EuclideanSpace.single i 1)
            + ((d : ℝ) - 2) * conformalField ψ (EuclideanSpace.single i 1) (ξ : 𝔼 d) ^ 2 :=
          fun ξ => by
      rw [laplacian_homExt_conformalField_eq hψ (EuclideanSpace.single i 1) ξ.2]
      simp only [RCLike.inner_apply, conj_trivial, smul_eq_mul]
      ring
    rw [integral_congr_ae (Filter.Eventually.of_forall fun ξ : sphere (0 : 𝔼 d) 1 =>
        (gradInner_self (homExt (conformalField ψ (EuclideanSpace.single i 1))) (ξ : 𝔼 d)).symm),
      sphere_green_identity d (conformalField ψ (EuclideanSpace.single i 1))
        (conformalField ψ (EuclideanSpace.single i 1)) hXsmooth hXsmooth,
      integral_congr_ae (Filter.Eventually.of_forall hpt),
      integral_add (hint_a i) ((hint_sq i).const_mul _), integral_const_mul]
    ring
  have hsum1 : ∑ i, ∫ ξ, conformalField ψ (EuclideanSpace.single i 1) (ξ : 𝔼 d)
        * fderiv ℝ (Δ (homExt ψ)) (ξ : 𝔼 d) (EuclideanSpace.single i 1) ∂(sphereMeasure (𝔼 d))
      = -∫ ξ, Δ (homExt ψ) (ξ : 𝔼 d) ^ 2 ∂(sphereMeasure (𝔼 d)) := by
    rw [← integral_finsetSum _ fun i _ => hint_a i]
    exact integral_gradient_laplacian hψ
  have hsum2 : ∑ i, ∫ ξ, conformalField ψ (EuclideanSpace.single i 1) (ξ : 𝔼 d) ^ 2
        ∂(sphereMeasure (𝔼 d)) = ∫ ξ, gradNormSq (homExt ψ) (ξ : 𝔼 d) ∂(sphereMeasure (𝔼 d)) := by
    rw [← integral_finsetSum _ fun i _ => hint_sq i]
    exact integral_congr_ae (Filter.Eventually.of_forall fun ξ : sphere (0 : 𝔼 d) 1 =>
      sum_sq_conformalField (ξ : 𝔼 d))
  rw [integral_congr_ae (Filter.Eventually.of_forall fun ξ : sphere (0 : 𝔼 d) 1 =>
      sum_sq_tangentialHessian_eq hψ ξ.2),
    integral_sub hint_Sum hint_gradPsi, integral_finsetSum _ fun i _ => hint_Xi i,
    Finset.sum_congr rfl (fun i _ => hi i), Finset.sum_sub_distrib, Finset.sum_neg_distrib,
    ← Finset.mul_sum, hsum1, hsum2]
  ring

/-- The Laplacian in the coordinate vectors. -/
theorem laplacian_eq_sum_single (f : (𝔼 d) → ℝ) (ξ : 𝔼 d) :
    Δ f ξ = ∑ i, fderiv ℝ (fderiv ℝ f) ξ (EuclideanSpace.single i 1)
      (EuclideanSpace.single i 1) := by
  rw [InnerProductSpace.laplacian_eq_iteratedFDeriv_orthonormalBasis f
    (EuclideanSpace.basisFun (Fin (d + 1)) ℝ)]
  simp [iteratedFDeriv_two_apply]

/-- The pointwise estimate `(⟨FᵗF, ∇²ψ⟩ - |∇u|² Δψ / 6)² ≤ |S'|² (|∇²ψ|² - (Δψ)² / 6)`. -/
theorem sq_gram_hessian_le {u : (𝔼 6) → 𝔼 k} {ψ : (𝔼 6) → ℝ} (hu : ContDiffOn ℝ ∞ (homExt u) {0}ᶜ)
    (hψ : ContDiffOn ℝ ∞ (homExt ψ) {0}ᶜ) {ξ : 𝔼 6} (hξ : ξ ∈ sphere (0 : 𝔼 6) 1) :
    0 ≤ stressNormSq u ξ ∧
    0 ≤ (∑ a, ∑ i, (fderiv ℝ (fderiv ℝ (homExt ψ)) ξ
            (EuclideanSpace.single a 1) (EuclideanSpace.single i 1)
          + ξ a * conformalField ψ (EuclideanSpace.single i 1) ξ
          + ξ i * conformalField ψ (EuclideanSpace.single a 1) ξ) ^ 2)
        - Δ (homExt ψ) ξ ^ 2 / 6 ∧
    ((∑ a, ∑ i, fderiv ℝ (fderiv ℝ (homExt ψ)) ξ (EuclideanSpace.single a 1)
          (EuclideanSpace.single i 1)
        * ⟪conformalField u (EuclideanSpace.single a 1) ξ,
            conformalField u (EuclideanSpace.single i 1) ξ⟫)
        - gradNormSq (homExt u) ξ * Δ (homExt ψ) ξ / 6) ^ 2
      ≤ stressNormSq u ξ * ((∑ a, ∑ i, (fderiv ℝ (fderiv ℝ (homExt ψ)) ξ
            (EuclideanSpace.single a 1) (EuclideanSpace.single i 1)
          + ξ a * conformalField ψ (EuclideanSpace.single i 1) ξ
          + ξ i * conformalField ψ (EuclideanSpace.single a 1) ξ) ^ 2)
        - Δ (homExt ψ) ξ ^ 2 / 6) := by
  have hξn : ‖ξ‖ = 1 := mem_sphere_zero_iff_norm.mp hξ
  have hξ0 : ξ ≠ 0 := by rintro rfl; simp at hξn
  have hsq : ∑ a, ξ a ^ 2 = 1 := by rw [sum_coord_sq, hξn, one_pow]
  have hX : ∑ a, ξ a * conformalField ψ (EuclideanSpace.single a 1) ξ = 0 := by
    have h := sum_coord_smul_conformalField ψ ξ
    rw [fderiv_homExt_apply_self_eq_zero hψ hξ0] at h
    simpa only [smul_eq_mul] using h
  set g : Fin 7 → Fin 7 → ℝ := fun a i => ⟪conformalField u (EuclideanSpace.single a 1) ξ,
    conformalField u (EuclideanSpace.single i 1) ξ⟫ with hg
  set D : Fin 7 → Fin 7 → ℝ := fun a i => fderiv ℝ (fderiv ℝ (homExt ψ)) ξ
    (EuclideanSpace.single a 1) (EuclideanSpace.single i 1) with hD
  set X : Fin 7 → ℝ := fun i => conformalField ψ (EuclideanSpace.single i 1) ξ with hXd
  have hg1 : ∀ i, ∑ a, ξ a * g a i = 0 := fun i => gram_tangential (d := 6) hu hξ i
  have hg2 : ∀ a, ∑ i, ξ i * g a i = 0 := fun a => by
    rw [← hg1 a]; exact Finset.sum_congr rfl fun i _ => by simp only [hg, real_inner_comm]
  have ht : ∀ i, ∑ a, ξ a * (D a i + ξ a * X i + ξ i * X a) = 0 := fun i => by
    have h1 := sum_coord_hessian (d := 6) hψ hξ0 (EuclideanSpace.single i 1)
    have h2 : ∑ a, ξ a * (D a i + ξ a * X i + ξ i * X a)
        = (∑ a, ξ a * D a i) + X i * (∑ a, ξ a ^ 2) + ξ i * ∑ a, ξ a * X a := by
      simp only [Finset.mul_sum, ← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun a _ => by ring
    rw [h2, hsq, hX, h1]; ring
  have h := matrix_tangential_cauchy_schwarz (n := 7) (by norm_num) (fun a => ξ a) hsq g
    (fun a i => D a i + ξ a * X i + ξ i * X a) hg1 ht
  have e1 : ∑ a, g a a = gradNormSq (homExt u) ξ := by
    rw [gradNormSq_homExt_eq_sum_conformalField (d := 6) u ξ]
    exact Finset.sum_congr rfl fun a _ => real_inner_self_eq_norm_sq _
  have e2 : ∑ a, (D a a + ξ a * X a + ξ a * X a) = Δ (homExt ψ) ξ := by
    rw [Finset.sum_add_distrib, Finset.sum_add_distrib, hX, laplacian_eq_sum_single]; simp [hD]
  have e3 : ∑ a, ∑ i, g a i * (D a i + ξ a * X i + ξ i * X a) = ∑ a, ∑ i, D a i * g a i := by
    have h1 : ∑ a, ∑ i, g a i * (ξ a * X i) = 0 := by
      rw [Finset.sum_comm]
      refine Finset.sum_eq_zero fun i _ => ?_
      have : ∑ a, g a i * (ξ a * X i) = X i * ∑ a, ξ a * g a i := by
        rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun a _ => by ring
      rw [this, hg1, mul_zero]
    have h2 : ∑ a, ∑ i, g a i * (ξ i * X a) = 0 := by
      refine Finset.sum_eq_zero fun a _ => ?_
      have : ∑ i, g a i * (ξ i * X a) = X a * ∑ i, ξ i * g a i := by
        rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun i _ => by ring
      rw [this, hg2, mul_zero]
    have h3 : ∑ a, ∑ i, g a i * (D a i + ξ a * X i + ξ i * X a) = (∑ a, ∑ i, D a i * g a i)
        + (∑ a, ∑ i, g a i * (ξ a * X i)) + ∑ a, ∑ i, g a i * (ξ i * X a) := by
      simp only [← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun i _ => by ring
    rw [h3, h1, h2, add_zero, add_zero]
  have n1 := sq_trace_le_of_tangential (fun a => ξ a) hsq g hg1
  have n2 := sq_trace_le_of_tangential (fun a => ξ a) hsq
    (fun a i => D a i + ξ a * X i + ξ i * X a) ht
  rw [e1] at n1
  rw [e2] at n2
  rw [e1, e2, e3] at h
  norm_num at h n1 n2
  refine ⟨?_, ?_, h⟩
  · change 0 ≤ (∑ a, ∑ i, g a i ^ 2) - gradNormSq (homExt u) ξ ^ 2 / 6
    linarith
  · linarith

/-- **The stress against trace-free Hessians** (`main.tex` lines 949–957). For a harmonic map `u`
and a function `ψ` on `S⁶`, `(∫ |∇u|² Δψ)² ≤ (15/2) Z (∫ (Δψ)² - 6 ∫ |∇ψ|²)`, `Z = ∫ |S'|²`. -/
theorem sq_integral_energy_laplacian_le {u : (𝔼 6) → 𝔼 k} {ψ : (𝔼 6) → ℝ} (hu : IsSmoothLink 6 k u)
    (hharm : IsHarmonicMapOn (homExt u) (sphere 0 1))
    (hψ : ContDiffOn ℝ ∞ (homExt ψ) {0}ᶜ) :
    (∫ ξ, gradNormSq (homExt u) ξ * Δ (homExt ψ) ξ ∂(sphereMeasure (𝔼 6))) ^ 2
      ≤ 15 / 2 * stressMass u * ((∫ ξ, Δ (homExt ψ) ξ ^ 2 ∂(sphereMeasure (𝔼 6)))
        - 6 * ∫ ξ, gradNormSq (homExt ψ) ξ ∂(sphereMeasure (𝔼 6))) := by
  have hL : ContinuousOn (Δ (homExt ψ)) {0}ᶜ :=
    (contDiffOn_laplacian hψ isOpen_compl_singleton).continuousOn
  have hE : ContinuousOn (gradNormSq (homExt u)) {0}ᶜ := continuousOn_gradNormSq hu.contDiffOn
  have hZ : ∀ v : 𝔼 6, ContinuousOn (conformalField u v) {0}ᶜ := fun v =>
    (contDiffOn_conformalField hu.contDiffOn v).continuousOn
  have hX : ∀ v : 𝔼 6, ContinuousOn (conformalField ψ v) {0}ᶜ := fun v =>
    (contDiffOn_conformalField hψ v).continuousOn
  have hc : ∀ a : Fin 7, ContinuousOn (fun ξ : 𝔼 6 => ξ a) {0}ᶜ := fun a =>
    (EuclideanSpace.proj a : (𝔼 6) →L[ℝ] ℝ).continuous.continuousOn
  have hD : ∀ v w : 𝔼 6, ContinuousOn (fun ξ => fderiv ℝ (fderiv ℝ (homExt ψ)) ξ v w) {0}ᶜ :=
    fun v w => continuousOn_fderiv_fderiv_apply hψ v w
  have cA : ContinuousOn (fun ξ : 𝔼 6 => ∑ a : Fin 7, ∑ i : Fin 7,
      fderiv ℝ (fderiv ℝ (homExt ψ)) ξ (EuclideanSpace.single a 1) (EuclideanSpace.single i 1)
        * ⟪conformalField u (EuclideanSpace.single a 1) ξ,
            conformalField u (EuclideanSpace.single i 1) ξ⟫) {0}ᶜ :=
    continuousOn_finsetSum _ fun a _ => continuousOn_finsetSum _ fun i _ =>
      (hD _ _).mul ((hZ _).inner (hZ _))
  have cT : ContinuousOn (fun ξ : 𝔼 6 => ∑ a : Fin 7, ∑ i : Fin 7,
      (fderiv ℝ (fderiv ℝ (homExt ψ)) ξ (EuclideanSpace.single a 1) (EuclideanSpace.single i 1)
        + ξ a * conformalField ψ (EuclideanSpace.single i 1) ξ
        + ξ i * conformalField ψ (EuclideanSpace.single a 1) ξ) ^ 2) {0}ᶜ :=
    continuousOn_finsetSum _ fun a _ => continuousOn_finsetSum _ fun i _ =>
      (((hD _ _).add ((hc a).mul (hX _))).add ((hc i).mul (hX _))).pow 2
  have iA := integrable_sphere_of_continuousOn 6 _ cA
  have iT := integrable_sphere_of_continuousOn 6 _ cT
  have iEL := integrable_sphere_of_continuousOn 6
    (fun ξ => gradNormSq (homExt u) ξ * Δ (homExt ψ) ξ) (hE.mul hL)
  have iL := integrable_sphere_of_continuousOn 6 (fun ξ => Δ (homExt ψ) ξ ^ 2) (hL.pow 2)
  have iS : Integrable (fun ξ : sphere (0 : 𝔼 6) 1 => stressNormSq u ξ) (sphereMeasure (𝔼 6)) :=
    integrable_sphere_of_continuousOn 6 (stressNormSq u)
      ((continuousOn_gramNormSq (d := 6) hu.contDiffOn).sub ((hE.pow 2).div_const 6))
  have h1 := integral_gram_hessian_eq (d := 6) hu hharm hψ
  have h2 := integral_sum_sq_tangentialHessian (d := 6) hψ
  have h := sq_integral_le_of_sq_le (iA.sub (iEL.div_const 6)) iS (iT.sub (iL.div_const 6))
    (fun ξ => (sq_gram_hessian_le hu.contDiffOn hψ ξ.2).1)
    (fun ξ => (sq_gram_hessian_le hu.contDiffOn hψ ξ.2).2.1)
    fun ξ => (sq_gram_hessian_le hu.contDiffOn hψ ξ.2).2.2
  have e1 := integral_sub iA (iEL.div_const 6)
  have e2 := integral_sub iT (iL.div_const 6)
  rw [integral_div] at e1 e2
  have hS : ∫ ξ, stressNormSq u ξ ∂(sphereMeasure (𝔼 6)) = stressMass u := rfl
  simp only [Pi.sub_apply] at h
  rw [e1, e2, hS, h1, h2] at h
  push_cast at h
  linarith

end HarmonicMap
