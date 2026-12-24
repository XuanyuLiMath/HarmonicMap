module

public import P2.QuadraticLadder
public import HarmonicMap.Sphere.Ladder
public import HarmonicMap.Sphere.CurrentOperator
public import HarmonicMap.Sphere.QuadraticMoment
public import HarmonicMap.Sphere.LadderPolar
public import HarmonicMap.Sphere.EnergyProduct
public import HarmonicMap.Sphere.Green
public import HarmonicMap.Sphere.Parseval
public import HarmonicMap.Sphere.HarmonicPoly
public import HarmonicMap.Sphere.RoundHarmonics
public import HarmonicMap.Calculus.LinearHomExt
public import HarmonicMap.LinearAlgebra.OrthonormalTrace

/-!
# The quadratic multiplication operator on `L²(Sᵈ)`

`main.tex` lines 2890–2920. The abstract operator `quadraticOp` of `HarmonicMap.Defs.QuadraticOp`,
instantiated by multiplication by the coordinates `⟨ξ, e i⟩` of an orthonormal frame: its a.e.
value is multiplication by `∑ i, c i ⟨ξ, e i⟩²`, the identity `∑ i, (e i)·((e i)·φ) = φ`, the
degree-one projection formula, and the spectral identity (**) that couples harmonic degrees two
apart.
-/

open MeasureTheory Metric
open scoped RealInnerProductSpace ENNReal ContDiff Laplacian

@[expose] public section

namespace HarmonicMap

variable {d : ℕ} (e : OrthonormalBasis (Fin (d + 1)) ℝ (EuclideanSpace ℝ (Fin (d + 1))))
  (c : Fin (d + 1) → ℝ)

/-- `ℝ^{n+1}`, the ambient space of `Sⁿ`. -/
local notation "𝔼 " n:max => EuclideanSpace ℝ (Fin (n + 1))

/-- `L²(Sⁿ)`. -/
local notation "𝓛 " n:max => Lp ℝ 2 (sphereMeasure (EuclideanSpace ℝ (Fin (n + 1))))

/-- Multiplication by `∑ i, c i ⟨ξ, e i⟩²`: the a.e. value of `quadraticOp` for coordinate
multiplications. -/
theorem coeFn_quadraticOp (φ : 𝓛 d) :
    ⇑(quadraticOp (fun i => sphereMul d (e i)) c φ)
      =ᵐ[sphereMeasure (𝔼 d)] fun ξ => (∑ i, c i * ⟪(ξ : 𝔼 d), e i⟫ ^ 2) * φ ξ := by
  have h2 : ∀ᵐ ξ ∂(sphereMeasure (𝔼 d)), ∀ i,
      (c i • sphereMul d (e i) (sphereMul d (e i) φ)) ξ
        = c i * ⟪(ξ : 𝔼 d), e i⟫ ^ 2 * φ ξ :=
    ae_all_iff.mpr fun i => by
      filter_upwards [Lp.coeFn_smul (c i) (sphereMul d (e i) (sphereMul d (e i) φ)),
        coeFn_sphereMul d (e i) (sphereMul d (e i) φ), coeFn_sphereMul d (e i) φ] with ξ h1 h2 h3
      rw [h1, Pi.smul_apply, h2, h3, smul_eq_mul]; ring
  rw [quadraticOp_apply]
  filter_upwards [Lp.coeFn_finsetSum Finset.univ
    fun i => c i • sphereMul d (e i) (sphereMul d (e i) φ), h2] with ξ h1 h2
  rw [h1, Finset.sum_apply, Finset.sum_congr rfl fun i _ => h2 i, ← Finset.sum_mul]

/-- `∑ i, (e i)·((e i)·φ) = φ` on `L²(Sᵈ)` for an orthonormal basis `e`. -/
theorem sum_sphereMul_basis (φ : 𝓛 d) :
    ∑ i, sphereMul d (e i) (sphereMul d (e i) φ) = φ := by
  refine Lp.ext ?_
  have hqo : quadraticOp (fun i => sphereMul d (e i)) (fun _ => 1) φ
      = ∑ i, sphereMul d (e i) (sphereMul d (e i) φ) := by
    rw [quadraticOp_apply]; exact Finset.sum_congr rfl fun i _ => one_smul _ _
  rw [← hqo]
  filter_upwards [coeFn_quadraticOp e (fun _ => 1) φ] with ξ hξ
  rw [hξ]
  by_cases hmem : (ξ : 𝔼 d) ∈ sphere (0 : 𝔼 d) 1
  · have : ∑ i, (1 : ℝ) * ⟪(ξ : 𝔼 d), e i⟫ ^ 2 = 1 := by
      simp only [one_mul, e.sum_sq_inner_left, mem_sphere_zero_iff_norm.mp hmem]; norm_num
    rw [this, one_mul]
  · exact absurd ξ.2 hmem

/-- The degree-one projection formula: `‖P_1 χ‖² = (d+1) ∑_k ⟨χ, (e_k)·o⟩²` for a constant
`o ∈ H_0`. -/
theorem exists_one_normSq_proj_one :
    ∃ o ∈ sphericalHarmonic d 0, ∀ χ : 𝓛 d,
      ‖(sphericalHarmonic d 1).starProjection χ‖ ^ 2
        = ((d : ℝ) + 1) * ∑ k, ⟪χ, sphereMul d (e k) o⟫ ^ 2 := by
  obtain ⟨o, ho, hoae⟩ := exists_mem_of_harmonicPoly (d := d) (j := 0) (P := 1)
    (MvPolynomial.isHomogeneous_one _ _) (by simp)
  have ho1 : ⇑o =ᵐ[sphereMeasure (𝔼 d)] fun _ => (1 : ℝ) := by
    filter_upwards [hoae] with ξ hξ; rw [hξ]; simp
  refine ⟨o, ho, fun χ => ?_⟩
  have hprojeq : ‖(sphericalHarmonic d 1).starProjection χ‖ ^ 2
      = ((d : ℝ) + 1) * ‖∫ ξ, χ ξ • (ξ : 𝔼 d) ∂(sphereMeasure (𝔼 d))‖ ^ 2 := norm_sq_proj_one χ
  rw [hprojeq]
  congr 1
  -- `‖∫ χ ξ • ξ‖² = ∑_k ⟪∫ χ ξ • ξ, e k⟫² = ∑_k ⟪χ, (e_k)·o⟫²`
  have hint_integrable : Integrable (fun ξ : sphere (0 : 𝔼 d) 1 => χ ξ • (ξ : 𝔼 d))
      (sphereMeasure (𝔼 d)) := by
    have hφint : Integrable (⇑χ) (sphereMeasure (𝔼 d)) := (Lp.memLp χ).integrable (by norm_num)
    refine Integrable.mono' hφint.norm
      ((Lp.aestronglyMeasurable χ).smul continuous_subtype_val.aestronglyMeasurable)
      (Filter.Eventually.of_forall fun ξ => ?_)
    rw [norm_smul, mem_sphere_zero_iff_norm.mp ξ.2, mul_one]
  rw [← e.sum_sq_inner_left]
  refine Finset.sum_congr rfl fun k _ => ?_
  have hint : ⟪∫ ξ, χ ξ • (ξ : 𝔼 d) ∂(sphereMeasure (𝔼 d)), e k⟫
      = ⟪χ, sphereMul d (e k) o⟫ := by
    rw [inner_eq_integral_of_aeeq χ (sphereMul d (e k) o) Filter.EventuallyEq.rfl
      (coeFn_sphereMul d (e k) o), real_inner_comm, ← integral_inner hint_integrable (e k)]
    refine integral_congr_ae ?_
    filter_upwards [ho1] with ξ hξ
    rw [real_inner_smul_right, hξ, real_inner_comm (e k) (ξ : 𝔼 d)]; ring
  rw [hint]

/-- The squared gradient of `homExt (∑ cᵢ ⟨·, eᵢ⟩²)` on the sphere. -/
private theorem gradNormSq_quadratic {ξ : EuclideanSpace ℝ (Fin (d + 1))}
    (hξ : ξ ∈ sphere (0 : EuclideanSpace ℝ (Fin (d + 1))) 1) :
    gradNormSq (homExt fun ζ => ∑ i, c i * ⟪ζ, e i⟫ ^ 2) ξ
      = 4 * (∑ i, c i ^ 2 * ⟪ξ, e i⟫ ^ 2 - (∑ i, c i * ⟪ξ, e i⟫ ^ 2) ^ 2) := by
  classical
  have hξ1 : ‖ξ‖ = 1 := mem_sphere_zero_iff_norm.mp hξ
  have hξ0 : ξ ≠ 0 := by intro h; rw [h, norm_zero] at hξ1; exact one_ne_zero hξ1.symm
  have hξmem : ξ ∈ ({0}ᶜ : Set (EuclideanSpace ℝ (Fin (d + 1)))) := by
    simp only [Set.mem_compl_iff, Set.mem_singleton_iff]; exact hξ0
  -- value of the degree-0 extension of a linear coordinate on the sphere
  have hcEval : ∀ a : EuclideanSpace ℝ (Fin (d + 1)),
      homExt (fun ζ => (⟪ζ, a⟫ : ℝ)) ξ = ⟪ξ, a⟫ := fun a => by
    simp only [homExt]; rw [hξ1, inv_one, one_smul]
  -- smoothness, hence differentiability, of a linear coordinate's extension
  have hdiff : ∀ a : EuclideanSpace ℝ (Fin (d + 1)),
      DifferentiableAt ℝ (homExt fun x => (⟪x, a⟫ : ℝ)) ξ := fun a => by
    have hcomm : (fun x : EuclideanSpace ℝ (Fin (d + 1)) => (⟪x, a⟫ : ℝ))
        = fun x => innerSL ℝ a x := by
      funext x; rw [innerSL_apply_apply, real_inner_comm]
    have hcd : ContDiffOn ℝ ∞ (homExt fun x : EuclideanSpace ℝ (Fin (d + 1)) => (⟪x, a⟫ : ℝ))
        {0}ᶜ := by rw [hcomm]; exact contDiffOn_homExt_clm (innerSL ℝ a)
    exact (hcd.differentiableOn (by simp)).differentiableAt
      (isOpen_compl_singleton.mem_nhds hξmem)
  -- derivative of a linear coordinate's extension in direction v
  have hfd : ∀ (a v : EuclideanSpace ℝ (Fin (d + 1))),
      fderiv ℝ (homExt fun x => (⟪x, a⟫ : ℝ)) ξ v = ⟪v, a⟫ - ⟪ξ, v⟫ * ⟪ξ, a⟫ := by
    intro a v
    have hcomm : (fun x : EuclideanSpace ℝ (Fin (d + 1)) => (⟪x, a⟫ : ℝ))
        = fun x => innerSL ℝ a x := by
      funext x; rw [innerSL_apply_apply, real_inner_comm]
    have h := conformalField_clm (innerSL ℝ a) v hξ
    rw [conformalField] at h
    rw [hcomm, h]
    simp only [innerSL_apply_apply, smul_eq_mul]
    rw [real_inner_comm a v, real_inner_comm a ξ]
  -- derivative of `F` in a frame direction `e k`
  -- differentiability of each summand, with the explicit beta-reduced function
  have hAdiff : ∀ i, DifferentiableAt ℝ
      (fun x => c i * (homExt (fun ζ => (⟪ζ, e i⟫ : ℝ)) x) ^ 2) ξ := fun i => by
    have h1 : DifferentiableAt ℝ (fun x => (homExt (fun ζ => (⟪ζ, e i⟫ : ℝ)) x) ^ 2) ξ :=
      (hdiff (e i)).pow 2
    exact h1.const_mul (c i)
  have hval : ∀ k, fderiv ℝ (homExt fun ζ => ∑ i, c i * ⟪ζ, e i⟫ ^ 2) ξ (e k)
      = 2 * ⟪ξ, e k⟫ * (c k - ∑ i, c i * ⟪ξ, e i⟫ ^ 2) := by
    intro k
    have hHF : HasFDerivAt (homExt fun ζ => ∑ i, c i * ⟪ζ, e i⟫ ^ 2)
        (∑ i, fderiv ℝ (fun x => c i * (homExt (fun ζ => (⟪ζ, e i⟫ : ℝ)) x) ^ 2) ξ) ξ :=
      HasFDerivAt.fun_sum (fun i _ => (hAdiff i).hasFDerivAt)
    rw [hHF.fderiv, sum_apply]
    have hterm : ∀ i, fderiv ℝ (fun x => c i * (homExt (fun ζ => (⟪ζ, e i⟫ : ℝ)) x) ^ 2) ξ (e k)
        = (if k = i then 2 * ⟪ξ, e k⟫ * c k else 0)
          - 2 * ⟪ξ, e k⟫ * (c i * ⟪ξ, e i⟫ ^ 2) := by
      intro i
      have hd : HasFDerivAt (fun x => c i * (homExt (fun ζ => (⟪ζ, e i⟫ : ℝ)) x) ^ 2)
          (c i • ((2 • (homExt (fun ζ => (⟪ζ, e i⟫ : ℝ)) ξ) ^ (2 - 1))
            • fderiv ℝ (homExt fun ζ => (⟪ζ, e i⟫ : ℝ)) ξ)) ξ :=
        ((hdiff (e i)).hasFDerivAt.pow 2).const_mul (c i)
      rw [hd.fderiv]
      simp only [smul_apply, smul_eq_mul, nsmul_eq_mul, Nat.cast_ofNat,
        Nat.add_one_sub_one, pow_one]
      rw [hfd (e i) (e k), hcEval (e i), e.inner_eq_ite k i]
      split_ifs with h
      · subst h; ring
      · ring
    simp only [hterm]
    rw [Finset.sum_sub_distrib, Finset.sum_ite_eq, ← Finset.mul_sum]
    simp only [Finset.mem_univ, ite_true]
    ring
  -- assemble: move the squared-gradient sum to the frame `e`, then expand
  rw [gradNormSq,
    sum_normSq_apply_orthonormalBasis (stdOrthonormalBasis ℝ _) e
      (fderiv ℝ (homExt fun ζ => ∑ i, c i * ⟪ζ, e i⟫ ^ 2) ξ)]
  simp only [hval, Real.norm_eq_abs, sq_abs]
  have hy : ∑ i, ⟪ξ, e i⟫ ^ 2 = 1 := by rw [e.sum_sq_inner_left, hξ1]; norm_num
  rw [Finset.sum_congr rfl fun k _ => show
      (2 * ⟪ξ, e k⟫ * (c k - ∑ i, c i * ⟪ξ, e i⟫ ^ 2)) ^ 2
        = 4 * (c k ^ 2 * ⟪ξ, e k⟫ ^ 2)
          - 8 * (∑ i, c i * ⟪ξ, e i⟫ ^ 2) * (c k * ⟪ξ, e k⟫ ^ 2)
          + 4 * (∑ i, c i * ⟪ξ, e i⟫ ^ 2) ^ 2 * ⟪ξ, e k⟫ ^ 2 from by ring]
  rw [Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum, ← Finset.mul_sum,
    ← Finset.mul_sum, hy]
  ring

/-- The pointwise Leibniz split of the Dirichlet density of a product of two scalar fields. -/
private theorem energy_split' {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] {φ G : E → ℝ} {ξ : E}
    (hφ : DifferentiableAt ℝ φ ξ) (hG : DifferentiableAt ℝ G ξ) :
    gradNormSq (fun ζ => φ ζ * G ζ) ξ
      = gradInner G (fun ζ => φ ζ ^ 2 * G ζ) ξ + G ξ ^ 2 * gradNormSq φ ξ := by
  have hφ2 : DifferentiableAt ℝ (fun ζ => φ ζ ^ 2) ξ := by
    have hrw : (fun ζ => φ ζ ^ 2) = fun ζ => φ ζ * φ ζ := funext fun ζ => pow_two (φ ζ)
    rw [hrw]; exact hφ.mul hφ
  simp only [gradNormSq, gradInner]
  set b := stdOrthonormalBasis ℝ E with hb
  have hd1 : ∀ i, fderiv ℝ (fun ζ => φ ζ * G ζ) ξ (b i)
      = φ ξ * fderiv ℝ G ξ (b i) + G ξ * fderiv ℝ φ ξ (b i) := by
    intro i
    rw [fderiv_fun_mul hφ hG]
    simp only [add_apply, smul_apply, smul_eq_mul]
  have hdsq : ∀ i, fderiv ℝ (fun ζ => φ ζ ^ 2) ξ (b i) = 2 * φ ξ * fderiv ℝ φ ξ (b i) := by
    intro i
    have hrw : (fun ζ => φ ζ ^ 2) = fun ζ => φ ζ * φ ζ := funext fun ζ => pow_two (φ ζ)
    rw [hrw, fderiv_fun_mul hφ hφ]
    simp only [add_apply, smul_apply, smul_eq_mul]; ring
  have hd2 : ∀ i, fderiv ℝ (fun ζ => φ ζ ^ 2 * G ζ) ξ (b i)
      = φ ξ ^ 2 * fderiv ℝ G ξ (b i) + G ξ * (2 * φ ξ * fderiv ℝ φ ξ (b i)) := by
    intro i
    rw [fderiv_fun_mul hφ2 hG]
    simp only [add_apply, smul_apply, smul_eq_mul, hdsq i]
  rw [Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [hd1 i, hd2 i]
  simp only [Real.norm_eq_abs, sq_abs, RCLike.inner_apply, conj_trivial]
  ring

/-- The energy of `(∑ cᵢ ⟨ξ, eᵢ⟩²) g` on `Sᵈ`: the Green split with the quadratic multiplier. -/
private theorem sphere_energy_quadratic_mul {g : EuclideanSpace ℝ (Fin (d + 1)) → ℝ}
    (hg : ContDiffOn ℝ ∞ (homExt g) {0}ᶜ) :
    ∫ ξ, gradNormSq (homExt fun ζ => (∑ i, c i * ⟪ζ, e i⟫ ^ 2) * g ζ) ξ
        ∂(sphereMeasure (EuclideanSpace ℝ (Fin (d + 1))))
      = -(∫ ξ, (∑ i, c i * ⟪(ξ : EuclideanSpace ℝ (Fin (d + 1))), e i⟫ ^ 2) ^ 2
            * (g ξ * Δ (homExt g) ξ) ∂(sphereMeasure (EuclideanSpace ℝ (Fin (d + 1)))))
        + ∫ ξ, 4 * (∑ i, c i ^ 2 * ⟪(ξ : EuclideanSpace ℝ (Fin (d + 1))), e i⟫ ^ 2
            - (∑ i, c i * ⟪(ξ : EuclideanSpace ℝ (Fin (d + 1))), e i⟫ ^ 2) ^ 2) * g ξ ^ 2
          ∂(sphereMeasure (EuclideanSpace ℝ (Fin (d + 1)))) := by
  set μ := sphereMeasure (EuclideanSpace ℝ (Fin (d + 1))) with hμ
  -- Smoothness of the quadratic multiplier `f` and of `f² g`.
  have hfcd : ContDiff ℝ ∞ (fun x : EuclideanSpace ℝ (Fin (d + 1)) => ∑ i, c i * ⟪x, e i⟫ ^ 2) := by
    refine ContDiff.sum fun i _ => ?_
    have hfe : (fun x : EuclideanSpace ℝ (Fin (d + 1)) => (⟪x, e i⟫ : ℝ)) = ⇑(innerSL ℝ (e i)) := by
      funext x; rw [innerSL_apply_apply]; exact real_inner_comm (e i) x
    have hcoord : ContDiff ℝ ∞ (fun x : EuclideanSpace ℝ (Fin (d + 1)) => (⟪x, e i⟫ : ℝ)) := by
      rw [hfe]; exact (innerSL ℝ (e i)).contDiff
    exact contDiff_const.mul (hcoord.pow 2)
  have hX : ContDiffOn ℝ ∞ (homExt fun x : EuclideanSpace ℝ (Fin (d + 1)) =>
      ∑ i, c i * ⟪x, e i⟫ ^ 2) {0}ᶜ := contDiffOn_homExt_of_contDiffOn hfcd.contDiffOn
  have hg' : ContDiffOn ℝ ∞ (homExt fun ζ => (∑ i, c i * ⟪ζ, e i⟫ ^ 2) ^ 2 * g ζ) {0}ᶜ := by
    have hrfl : (homExt fun ζ => (∑ i, c i * ⟪ζ, e i⟫ ^ 2) ^ 2 * g ζ)
        = fun ζ => (homExt (fun x : EuclideanSpace ℝ (Fin (d + 1)) => ∑ i, c i * ⟪x, e i⟫ ^ 2) ζ) ^ 2
            * homExt g ζ := rfl
    rw [hrfl]; exact (hX.pow 2).mul hg
  -- Green's identity with the two fields `g` and `f² g`.
  have hGreen := sphere_green_identity d g (fun ζ => (∑ i, c i * ⟪ζ, e i⟫ ^ 2) ^ 2 * g ζ) hg hg'
  rw [← hμ] at hGreen
  -- Integrability of the two summands on the compact sphere.
  have hIA : Integrable (fun ξ : sphere (0 : EuclideanSpace ℝ (Fin (d + 1))) 1 =>
      gradInner (homExt g) (homExt fun ζ => (∑ i, c i * ⟪ζ, e i⟫ ^ 2) ^ 2 * g ζ) ↑ξ) μ :=
    integrable_sphere_of_continuousOn d _ (continuousOn_gradInner hg hg' isOpen_compl_singleton)
  have cg : Continuous (fun ξ : sphere (0 : EuclideanSpace ℝ (Fin (d + 1))) 1 => g ↑ξ) :=
    continuous_sphere_restrict hg.continuousOn
  have cf : Continuous (fun ξ : sphere (0 : EuclideanSpace ℝ (Fin (d + 1))) 1 =>
      ∑ i, c i * ⟪(↑ξ : EuclideanSpace ℝ (Fin (d + 1))), e i⟫ ^ 2) :=
    continuous_finsetSum _ fun i _ =>
      continuous_const.mul ((continuous_subtype_val.inner continuous_const).pow 2)
  have cf2 : Continuous (fun ξ : sphere (0 : EuclideanSpace ℝ (Fin (d + 1))) 1 =>
      ∑ i, c i ^ 2 * ⟪(↑ξ : EuclideanSpace ℝ (Fin (d + 1))), e i⟫ ^ 2) :=
    continuous_finsetSum _ fun i _ =>
      continuous_const.mul ((continuous_subtype_val.inner continuous_const).pow 2)
  have hIB : Integrable (fun ξ : sphere (0 : EuclideanSpace ℝ (Fin (d + 1))) 1 =>
      4 * (∑ i, c i ^ 2 * ⟪(↑ξ : EuclideanSpace ℝ (Fin (d + 1))), e i⟫ ^ 2
          - (∑ i, c i * ⟪(↑ξ : EuclideanSpace ℝ (Fin (d + 1))), e i⟫ ^ 2) ^ 2) * g ↑ξ ^ 2) μ :=
    integrable_sphere_of_continuous d _
      ((continuous_const.mul (cf2.sub (cf.pow 2))).mul (cg.pow 2))
  -- The pointwise energy identity on the sphere.
  have hpt : ∀ ξ : sphere (0 : EuclideanSpace ℝ (Fin (d + 1))) 1,
      gradNormSq (homExt fun ζ => (∑ i, c i * ⟪ζ, e i⟫ ^ 2) * g ζ) ↑ξ
        = gradInner (homExt g) (homExt fun ζ => (∑ i, c i * ⟪ζ, e i⟫ ^ 2) ^ 2 * g ζ) ↑ξ
          + 4 * (∑ i, c i ^ 2 * ⟪(↑ξ : EuclideanSpace ℝ (Fin (d + 1))), e i⟫ ^ 2
              - (∑ i, c i * ⟪(↑ξ : EuclideanSpace ℝ (Fin (d + 1))), e i⟫ ^ 2) ^ 2) * g ↑ξ ^ 2 := by
    intro ξ
    have hξ1 : ‖(↑ξ : EuclideanSpace ℝ (Fin (d + 1)))‖ = 1 := mem_sphere_zero_iff_norm.mp ξ.2
    have hξmem : (↑ξ : EuclideanSpace ℝ (Fin (d + 1))) ∈ ({0}ᶜ : Set _) := by
      simpa using ne_zero_of_mem_unit_sphere ξ
    have hφd : DifferentiableAt ℝ
        (homExt fun x : EuclideanSpace ℝ (Fin (d + 1)) => ∑ i, c i * ⟪x, e i⟫ ^ 2) ↑ξ :=
      (hX.differentiableOn (by simp)).differentiableAt (isOpen_compl_singleton.mem_nhds hξmem)
    have hGd : DifferentiableAt ℝ (homExt g) ↑ξ :=
      (hg.differentiableOn (by simp)).differentiableAt (isOpen_compl_singleton.mem_nhds hξmem)
    have hGξ : homExt g ↑ξ = g ↑ξ := by simp only [homExt]; rw [hξ1, inv_one, one_smul]
    have hkeyA : gradNormSq (homExt fun x : EuclideanSpace ℝ (Fin (d + 1)) =>
          ∑ i, c i * ⟪x, e i⟫ ^ 2) ↑ξ
        = 4 * (∑ i, c i ^ 2 * ⟪(↑ξ : EuclideanSpace ℝ (Fin (d + 1))), e i⟫ ^ 2
            - (∑ i, c i * ⟪(↑ξ : EuclideanSpace ℝ (Fin (d + 1))), e i⟫ ^ 2) ^ 2) :=
      gradNormSq_quadratic e c ξ.2
    have hgi : gradInner (homExt g)
          (fun ζ => (homExt (fun x : EuclideanSpace ℝ (Fin (d + 1)) => ∑ i, c i * ⟪x, e i⟫ ^ 2) ζ) ^ 2
            * homExt g ζ) ↑ξ
        = gradInner (homExt g) (homExt fun ζ => (∑ i, c i * ⟪ζ, e i⟫ ^ 2) ^ 2 * g ζ) ↑ξ := rfl
    calc gradNormSq (homExt fun ζ => (∑ i, c i * ⟪ζ, e i⟫ ^ 2) * g ζ) ↑ξ
        = gradInner (homExt g)
              (fun ζ => (homExt (fun x : EuclideanSpace ℝ (Fin (d + 1)) => ∑ i, c i * ⟪x, e i⟫ ^ 2) ζ)
                ^ 2 * homExt g ζ) ↑ξ
            + homExt g ↑ξ ^ 2
              * gradNormSq (homExt fun x : EuclideanSpace ℝ (Fin (d + 1)) =>
                  ∑ i, c i * ⟪x, e i⟫ ^ 2) ↑ξ :=
          energy_split' hφd hGd
      _ = gradInner (homExt g) (homExt fun ζ => (∑ i, c i * ⟪ζ, e i⟫ ^ 2) ^ 2 * g ζ) ↑ξ
            + 4 * (∑ i, c i ^ 2 * ⟪(↑ξ : EuclideanSpace ℝ (Fin (d + 1))), e i⟫ ^ 2
                - (∑ i, c i * ⟪(↑ξ : EuclideanSpace ℝ (Fin (d + 1))), e i⟫ ^ 2) ^ 2) * g ↑ξ ^ 2 := by
          rw [hgi, hGξ, hkeyA]; ring
  -- Rewriting Green's right-hand side into the target shape.
  have hfirst : (∫ ξ, ⟪Δ (homExt g) (↑ξ : EuclideanSpace ℝ (Fin (d + 1))),
          (fun ζ => (∑ i, c i * ⟪ζ, e i⟫ ^ 2) ^ 2 * g ζ) ↑ξ⟫ ∂μ)
      = ∫ ξ, (∑ i, c i * ⟪(↑ξ : EuclideanSpace ℝ (Fin (d + 1))), e i⟫ ^ 2) ^ 2
          * (g ↑ξ * Δ (homExt g) ↑ξ) ∂μ := by
    refine integral_congr_ae (Filter.Eventually.of_forall fun ξ => ?_)
    simp only [RCLike.inner_apply, conj_trivial]; ring
  calc ∫ ξ, gradNormSq (homExt fun ζ => (∑ i, c i * ⟪ζ, e i⟫ ^ 2) * g ζ) ξ ∂μ
      = ∫ ξ, (gradInner (homExt g) (homExt fun ζ => (∑ i, c i * ⟪ζ, e i⟫ ^ 2) ^ 2 * g ζ) ↑ξ
          + 4 * (∑ i, c i ^ 2 * ⟪(↑ξ : EuclideanSpace ℝ (Fin (d + 1))), e i⟫ ^ 2
              - (∑ i, c i * ⟪(↑ξ : EuclideanSpace ℝ (Fin (d + 1))), e i⟫ ^ 2) ^ 2) * g ↑ξ ^ 2) ∂μ :=
        integral_congr_ae (Filter.Eventually.of_forall hpt)
    _ = (∫ ξ, gradInner (homExt g) (homExt fun ζ => (∑ i, c i * ⟪ζ, e i⟫ ^ 2) ^ 2 * g ζ) ↑ξ ∂μ)
          + ∫ ξ, 4 * (∑ i, c i ^ 2 * ⟪(↑ξ : EuclideanSpace ℝ (Fin (d + 1))), e i⟫ ^ 2
              - (∑ i, c i * ⟪(↑ξ : EuclideanSpace ℝ (Fin (d + 1))), e i⟫ ^ 2) ^ 2) * g ↑ξ ^ 2 ∂μ :=
        integral_add hIA hIB
    _ = (-∫ ξ, ⟪Δ (homExt g) (↑ξ : EuclideanSpace ℝ (Fin (d + 1))),
            (fun ζ => (∑ i, c i * ⟪ζ, e i⟫ ^ 2) ^ 2 * g ζ) ↑ξ⟫ ∂μ)
          + ∫ ξ, 4 * (∑ i, c i ^ 2 * ⟪(↑ξ : EuclideanSpace ℝ (Fin (d + 1))), e i⟫ ^ 2
              - (∑ i, c i * ⟪(↑ξ : EuclideanSpace ℝ (Fin (d + 1))), e i⟫ ^ 2) ^ 2) * g ↑ξ ^ 2 ∂μ := by
        rw [hGreen]
    _ = -(∫ ξ, (∑ i, c i * ⟪(↑ξ : EuclideanSpace ℝ (Fin (d + 1))), e i⟫ ^ 2) ^ 2
            * (g ↑ξ * Δ (homExt g) ↑ξ) ∂μ)
          + ∫ ξ, 4 * (∑ i, c i ^ 2 * ⟪(↑ξ : EuclideanSpace ℝ (Fin (d + 1))), e i⟫ ^ 2
              - (∑ i, c i * ⟪(↑ξ : EuclideanSpace ℝ (Fin (d + 1))), e i⟫ ^ 2) ^ 2) * g ↑ξ ^ 2 ∂μ := by
        rw [hfirst]

/-- The energy value `∫ |∇(f p)|² + (4 - λ) ∫ (f p)² = 4 ∑ cₖ² ‖Sₖ φ‖²`, where `f = ∑ cᵢ ⟨·, eᵢ⟩²`,
`p = eval P` for a harmonic polynomial `P` with `Δ (homExt p) = -λ p`, and `φ` is a.e. `p`. -/
private theorem quadraticOp_energy_value {P : MvPolynomial (Fin (d + 1)) ℝ}
    {p : EuclideanSpace ℝ (Fin (d + 1)) → ℝ}
    (hp : p = fun x => MvPolynomial.eval (fun i => x i) P)
    {g : EuclideanSpace ℝ (Fin (d + 1)) → ℝ}
    (hg : g = fun x => (∑ i, c i * ⟪x, e i⟫ ^ 2) * p x)
    {φ : Lp ℝ 2 (sphereMeasure (EuclideanSpace ℝ (Fin (d + 1))))}
    (hφP : ⇑φ =ᵐ[sphereMeasure (EuclideanSpace ℝ (Fin (d + 1)))]
      fun ξ => MvPolynomial.eval (fun i => (↑ξ : EuclideanSpace ℝ (Fin (d + 1))) i) P)
    (lam : ℝ)
    (hlap : ∀ ξ : sphere (0 : EuclideanSpace ℝ (Fin (d + 1))) 1,
      Δ (homExt p) ↑ξ = -lam * p ↑ξ) :
    (∫ ξ, gradNormSq (homExt g) ξ ∂(sphereMeasure (EuclideanSpace ℝ (Fin (d + 1)))))
      + (4 - lam) * (∫ ξ, ‖g ↑ξ‖ ^ 2 ∂(sphereMeasure (EuclideanSpace ℝ (Fin (d + 1)))))
      = 4 * ∑ k, c k ^ 2 * ‖sphereMul d (e k) φ‖ ^ 2 := by
  classical
  have hp_cd : ContDiffOn ℝ ∞ (homExt p) {0}ᶜ := by rw [hp]; exact contDiffOn_homExt_evalPoly d P
  have hcp : Continuous (fun ξ : sphere (0 : EuclideanSpace ℝ (Fin (d + 1))) 1 => p ↑ξ) :=
    continuous_sphere_restrict hp_cd.continuousOn
  have hcf : Continuous (fun ξ : sphere (0 : EuclideanSpace ℝ (Fin (d + 1))) 1 =>
      ∑ i, c i * ⟪(↑ξ : EuclideanSpace ℝ (Fin (d + 1))), e i⟫ ^ 2) :=
    continuous_finsetSum _ fun i _ =>
      continuous_const.mul ((continuous_subtype_val.inner continuous_const).pow 2)
  have hck : ∀ k, Continuous (fun ξ : sphere (0 : EuclideanSpace ℝ (Fin (d + 1))) 1 =>
      ⟪(↑ξ : EuclideanSpace ℝ (Fin (d + 1))), e k⟫) := fun k =>
    continuous_subtype_val.inner continuous_const
  obtain ⟨II, hII⟩ : ∃ II : ℝ, II = ∫ ξ,
      (∑ i, c i * ⟪(↑ξ : EuclideanSpace ℝ (Fin (d + 1))), e i⟫ ^ 2) ^ 2
        * p ↑ξ ^ 2 ∂(sphereMeasure (EuclideanSpace ℝ (Fin (d + 1)))) := ⟨_, rfl⟩
  obtain ⟨JJ, hJJ⟩ : ∃ JJ : ℝ, JJ = ∫ ξ,
      (∑ k, c k ^ 2 * ⟪(↑ξ : EuclideanSpace ℝ (Fin (d + 1))), e k⟫ ^ 2)
        * p ↑ξ ^ 2 ∂(sphereMeasure (EuclideanSpace ℝ (Fin (d + 1)))) := ⟨_, rfl⟩
  have hV2 : (∫ ξ, ‖g ↑ξ‖ ^ 2 ∂(sphereMeasure (EuclideanSpace ℝ (Fin (d + 1))))) = II := by
    rw [hII]; refine integral_congr_ae (Filter.Eventually.of_forall fun ξ => ?_)
    simp only [hg, Real.norm_eq_abs, sq_abs]; ring
  have hS3 := sphere_energy_quadratic_mul e c hp_cd
  rw [← hg] at hS3
  have hA : (∫ ξ, (∑ i, c i * ⟪(↑ξ : EuclideanSpace ℝ (Fin (d + 1))), e i⟫ ^ 2) ^ 2
        * (p ↑ξ * Δ (homExt p) ↑ξ) ∂(sphereMeasure (EuclideanSpace ℝ (Fin (d + 1)))))
      = -lam * II := by
    rw [hII, ← integral_const_mul]
    refine integral_congr_ae (Filter.Eventually.of_forall fun ξ => ?_)
    simp only [hlap ξ]; ring
  have hintJJ : Integrable (fun ξ : sphere (0 : EuclideanSpace ℝ (Fin (d + 1))) 1 =>
      4 * ((∑ k, c k ^ 2 * ⟪(↑ξ : EuclideanSpace ℝ (Fin (d + 1))), e k⟫ ^ 2) * p ↑ξ ^ 2))
      (sphereMeasure (EuclideanSpace ℝ (Fin (d + 1)))) :=
    integrable_sphere_of_continuous d _ (continuous_const.mul ((continuous_finsetSum _ fun k _ =>
      continuous_const.mul ((hck k).pow 2)).mul (hcp.pow 2)))
  have hintII : Integrable (fun ξ : sphere (0 : EuclideanSpace ℝ (Fin (d + 1))) 1 =>
      4 * ((∑ i, c i * ⟪(↑ξ : EuclideanSpace ℝ (Fin (d + 1))), e i⟫ ^ 2) ^ 2 * p ↑ξ ^ 2))
      (sphereMeasure (EuclideanSpace ℝ (Fin (d + 1)))) :=
    integrable_sphere_of_continuous d _ (continuous_const.mul ((hcf.pow 2).mul (hcp.pow 2)))
  have hBint : (∫ ξ, 4 * (∑ i, c i ^ 2 * ⟪(↑ξ : EuclideanSpace ℝ (Fin (d + 1))), e i⟫ ^ 2
        - (∑ i, c i * ⟪(↑ξ : EuclideanSpace ℝ (Fin (d + 1))), e i⟫ ^ 2) ^ 2) * p ↑ξ ^ 2
        ∂(sphereMeasure (EuclideanSpace ℝ (Fin (d + 1)))))
      = 4 * JJ - 4 * II := by
    rw [hJJ, hII, ← integral_const_mul, ← integral_const_mul, ← integral_sub hintJJ hintII]
    refine integral_congr_ae (Filter.Eventually.of_forall fun ξ => ?_); ring
  have hSk : ∀ k, ‖sphereMul d (e k) φ‖ ^ 2
      = ∫ ξ, ⟪(↑ξ : EuclideanSpace ℝ (Fin (d + 1))), e k⟫ ^ 2 * p ↑ξ ^ 2
        ∂(sphereMeasure (EuclideanSpace ℝ (Fin (d + 1)))) := by
    intro k
    rw [← real_inner_self_eq_norm_sq, inner_eq_integral_of_aeeq _ _
      (coeFn_sphereMul d (e k) φ) (coeFn_sphereMul d (e k) φ)]
    refine integral_congr_ae ?_
    filter_upwards [hφP] with ξ hξ
    simp only [hp]; rw [hξ]; ring
  have hJJsum : JJ = ∑ k, c k ^ 2 * ‖sphereMul d (e k) φ‖ ^ 2 := by
    rw [hJJ, show (fun ξ : sphere (0 : EuclideanSpace ℝ (Fin (d + 1))) 1 =>
        (∑ k, c k ^ 2 * ⟪(↑ξ : EuclideanSpace ℝ (Fin (d + 1))), e k⟫ ^ 2) * p ↑ξ ^ 2)
        = fun ξ : sphere (0 : EuclideanSpace ℝ (Fin (d + 1))) 1 =>
          ∑ k, c k ^ 2 * (⟪(↑ξ : EuclideanSpace ℝ (Fin (d + 1))), e k⟫ ^ 2 * p ↑ξ ^ 2)
        from funext fun ξ => by
          simp only [Finset.sum_mul]; exact Finset.sum_congr rfl fun k _ => by ring]
    refine (integral_finsetSum Finset.univ fun k _ => integrable_sphere_of_continuous d _
      (continuous_const.mul (((hck k).pow 2).mul (hcp.pow 2)))).trans ?_
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [hSk k]; exact integral_const_mul _ _
  rw [hS3, hA, hBint, hV2, hJJsum]; ring

/-- Parseval repackaging: the degree-coupling `HasSum` with the energy integral as its value. -/
private theorem hasSum_quadraticOp_aux {g : EuclideanSpace ℝ (Fin (d + 1)) → ℝ}
    (hg_cd : ContDiffOn ℝ ∞ (homExt g) {0}ᶜ)
    (T : Lp ℝ 2 (sphereMeasure (EuclideanSpace ℝ (Fin (d + 1))))) (lam : ℝ)
    (hcomp : ∀ i, ‖(sphericalHarmonic d i).starProjection T‖ ^ 2 = harmonicComponentSq d i g) :
    HasSum (fun i => (sphericalEigenvalue d i - lam + 4)
      * ‖(sphericalHarmonic d i).starProjection T‖ ^ 2)
      ((∫ ξ, gradNormSq (homExt g) ξ ∂(sphereMeasure (EuclideanSpace ℝ (Fin (d + 1)))))
        + (4 - lam) * (∫ ξ, ‖g ↑ξ‖ ^ 2 ∂(sphereMeasure (EuclideanSpace ℝ (Fin (d + 1)))))) := by
  have hD := sphere_dirichlet_parseval d g hg_cd
  have hL := sphere_l2_parseval d g hg_cd
  have H := hD.add (hL.mul_left (4 - lam))
  rw [show (fun i => (sphericalEigenvalue d i - lam + 4)
        * ‖(sphericalHarmonic d i).starProjection T‖ ^ 2)
      = fun i => sphericalEigenvalue d i * harmonicComponentSq d i g
        + (4 - lam) * harmonicComponentSq d i g from
    funext fun i => by rw [hcomp i]; ring]
  exact H

/-- The degree-coupling `HasSum` with the closed-form value `4 ∑ cₖ² ‖Sₖ φ‖²`. -/
private theorem hasSum_quadraticOp_final {P : MvPolynomial (Fin (d + 1)) ℝ}
    {p : EuclideanSpace ℝ (Fin (d + 1)) → ℝ}
    (hp : p = fun x => MvPolynomial.eval (fun i => x i) P)
    {g : EuclideanSpace ℝ (Fin (d + 1)) → ℝ}
    (hg : g = fun x => (∑ i, c i * ⟪x, e i⟫ ^ 2) * p x)
    {φ : Lp ℝ 2 (sphereMeasure (EuclideanSpace ℝ (Fin (d + 1))))}
    (hφP : ⇑φ =ᵐ[sphereMeasure (EuclideanSpace ℝ (Fin (d + 1)))]
      fun ξ => MvPolynomial.eval (fun i => (↑ξ : EuclideanSpace ℝ (Fin (d + 1))) i) P)
    (lam : ℝ)
    (hlap : ∀ ξ : sphere (0 : EuclideanSpace ℝ (Fin (d + 1))) 1,
      Δ (homExt p) ↑ξ = -lam * p ↑ξ)
    (hg_cd : ContDiffOn ℝ ∞ (homExt g) {0}ᶜ)
    (T : Lp ℝ 2 (sphereMeasure (EuclideanSpace ℝ (Fin (d + 1)))))
    (hcomp : ∀ i, ‖(sphericalHarmonic d i).starProjection T‖ ^ 2 = harmonicComponentSq d i g) :
    HasSum (fun i => (sphericalEigenvalue d i - lam + 4)
      * ‖(sphericalHarmonic d i).starProjection T‖ ^ 2)
      (4 * ∑ k, c k ^ 2 * ‖sphereMul d (e k) φ‖ ^ 2) := by
  have hv := quadraticOp_energy_value e c hp hg hφP lam hlap
  exact hv ▸ (hasSum_quadraticOp_aux hg_cd T lam hcomp)

/-- **The spectral identity (\*\*)**: for `φ ∈ H j`, the coupling of degrees two apart. The energy
`∑_i (λ_i − λ_j + 4) ‖Π_i (∑ cₖ ⟨·, eₖ⟩²) φ‖²` equals `4 ∑ₖ cₖ² ‖⟨·, eₖ⟩ φ‖²`. -/
theorem hasSum_quadraticOp {j : ℕ}
    {φ : Lp ℝ 2 (sphereMeasure (EuclideanSpace ℝ (Fin (d + 1))))}
    (hφ : φ ∈ sphericalHarmonic d j) :
    HasSum (fun i => (sphericalEigenvalue d i - sphericalEigenvalue d j + 4)
      * ‖(sphericalHarmonic d i).starProjection (quadraticOp (fun i => sphereMul d (e i)) c φ)‖ ^ 2)
      (4 * ∑ k, c k ^ 2 * ‖sphereMul d (e k) φ‖ ^ 2) := by
  classical
  obtain ⟨P, hP, hP', hφP⟩ := exists_harmonicPoly_of_mem hφ
  obtain ⟨p, hp⟩ : ∃ p : EuclideanSpace ℝ (Fin (d + 1)) → ℝ,
      p = fun x => MvPolynomial.eval (fun i => x i) P := ⟨_, rfl⟩
  obtain ⟨g, hg⟩ : ∃ g : EuclideanSpace ℝ (Fin (d + 1)) → ℝ,
      g = fun x => (∑ i, c i * ⟪x, e i⟫ ^ 2) * p x := ⟨_, rfl⟩
  set T := quadraticOp (fun i => sphereMul d (e i)) c φ with hT
  have hp_cd : ContDiffOn ℝ ∞ (homExt p) {0}ᶜ := by rw [hp]; exact contDiffOn_homExt_evalPoly d P
  have hf_cd : ContDiffOn ℝ ∞ (homExt fun x : EuclideanSpace ℝ (Fin (d + 1)) =>
      ∑ i, c i * ⟪x, e i⟫ ^ 2) {0}ᶜ := by
    refine contDiffOn_homExt_of_contDiffOn (ContDiff.contDiffOn (ContDiff.sum fun i _ => ?_))
    have hfe : (fun x : EuclideanSpace ℝ (Fin (d + 1)) => (⟪x, e i⟫ : ℝ)) = ⇑(innerSL ℝ (e i)) := by
      funext x; rw [innerSL_apply_apply]; exact real_inner_comm (e i) x
    have hcoord : ContDiff ℝ ∞ (fun x : EuclideanSpace ℝ (Fin (d + 1)) => (⟪x, e i⟫ : ℝ)) := by
      rw [hfe]; exact (innerSL ℝ (e i)).contDiff
    exact contDiff_const.mul (hcoord.pow 2)
  have hg_cd : ContDiffOn ℝ ∞ (homExt g) {0}ᶜ := by rw [hg]; exact hf_cd.mul hp_cd
  have hlap : ∀ ξ : sphere (0 : EuclideanSpace ℝ (Fin (d + 1))) 1,
      Δ (homExt p) ↑ξ = -(sphericalEigenvalue d j) * p ↑ξ := fun ξ => by
    rw [hp]; exact laplacian_homExt_harmonicPoly d j P hP hP' ↑ξ ξ.2
  have h1 := coeFn_quadraticOp e c φ
  rw [← hT] at h1
  have hTae : (fun ξ : sphere (0 : EuclideanSpace ℝ (Fin (d + 1))) 1 => g ↑ξ)
      =ᵐ[sphereMeasure (EuclideanSpace ℝ (Fin (d + 1)))] ⇑T := by
    filter_upwards [h1, hφP] with ξ ha hb
    simp only [hg, hp]; rw [ha, hb]
  have hcomp : ∀ i, ‖(sphericalHarmonic d i).starProjection T‖ ^ 2 = harmonicComponentSq d i g := by
    intro i
    rw [harmonicComponentSq_eq_normSq d i g, harmonicProj_of_ae_eq hTae]
  exact hasSum_quadraticOp_final e c hp hg hφP (sphericalEigenvalue d j) hlap hg_cd T hcomp

end HarmonicMap
