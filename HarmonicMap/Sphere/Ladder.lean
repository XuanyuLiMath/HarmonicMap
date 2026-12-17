module

public import HarmonicMap.Defs.HarmonicLadder
public import HarmonicMap.Analysis.L2Parseval
public import HarmonicMap.Sphere.Parseval
public import HarmonicMap.Sphere.Moments

/-!
# Multiplication by a coordinate moves the degree of a spherical harmonic by one

`main.tex` lines 576–599, without the explicit basis `Y_l`: for a homogeneous harmonic polynomial
`P` of degree `l`, `⟨x, e⟩ P = G + |x|² Q` with `G`, `Q` harmonic of degrees `l + 1`, `l - 1`
(`Q = ∂_e P / (2 l + d - 1)`), and the Dirichlet energy of `⟨ξ, e⟩ P`, computed in two ways, gives
the energy identity of `HarmonicLadder`. All statements are for every dimension `d`.
-/

open MeasureTheory Metric
open scoped ContDiff Laplacian RealInnerProductSpace ENNReal

@[expose] public section

namespace HarmonicMap

/-- `sphereMul` multiplies by `⟨ξ, e⟩`. -/
theorem coeFn_sphereMul (d : ℕ) (e : EuclideanSpace ℝ (Fin (d + 1)))
    (φ : Lp ℝ 2 (sphereMeasure (EuclideanSpace ℝ (Fin (d + 1))))) :
    ⇑(sphereMul d e φ) =ᵐ[sphereMeasure (EuclideanSpace ℝ (Fin (d + 1)))]
      fun ξ => ⟪(ξ : EuclideanSpace ℝ (Fin (d + 1))), e⟫ * φ ξ := by
  sorry

/-- A degree-`j` spherical harmonic is the restriction of one harmonic homogeneous polynomial. -/
theorem exists_harmonicPoly_of_mem {d j : ℕ}
    {φ : Lp ℝ 2 (sphereMeasure (EuclideanSpace ℝ (Fin (d + 1))))}
    (hφ : φ ∈ sphericalHarmonic d j) :
    ∃ P : MvPolynomial (Fin (d + 1)) ℝ, P.IsHomogeneous j ∧
      (∑ i, (MvPolynomial.pderiv i) ((MvPolynomial.pderiv i) P)) = 0 ∧
      φ =ᵐ[sphereMeasure (EuclideanSpace ℝ (Fin (d + 1)))]
        fun ξ => MvPolynomial.eval (fun i => (ξ : EuclideanSpace ℝ (Fin (d + 1))) i) P := by
  sorry

/-- `⟨x, e⟩ P = G + |x|² Q` with `G`, `Q` harmonic of degrees `l + 2`, `l`, for `P` harmonic of
degree `l + 1` (`main.tex` lines 328–339 and 586–592). -/
theorem exists_inner_mul_harmonicPoly {d l : ℕ} (e : EuclideanSpace ℝ (Fin (d + 1)))
    {P : MvPolynomial (Fin (d + 1)) ℝ} (hP : P.IsHomogeneous (l + 1))
    (hP' : (∑ i, (MvPolynomial.pderiv i) ((MvPolynomial.pderiv i) P)) = 0) :
    ∃ G Q : MvPolynomial (Fin (d + 1)) ℝ, G.IsHomogeneous (l + 2) ∧
      (∑ i, (MvPolynomial.pderiv i) ((MvPolynomial.pderiv i) G)) = 0 ∧ Q.IsHomogeneous l ∧
      (∑ i, (MvPolynomial.pderiv i) ((MvPolynomial.pderiv i) Q)) = 0 ∧
      ∀ x : EuclideanSpace ℝ (Fin (d + 1)),
        ⟪x, e⟫ * MvPolynomial.eval (fun i => x i) P
          = MvPolynomial.eval (fun i => x i) G + ‖x‖ ^ 2 * MvPolynomial.eval (fun i => x i) Q := by
  sorry

/-- The energy of `⟨ξ, e⟩ g` (the product rule behind the diagonal term of `[X, x] = 1 - x²`,
`main.tex` line 593): `∫ |∇(x g)|² = -∫ x² g Δg + ∫ (1 - x²) g²` for a unit vector `e`. -/
theorem sphere_energy_inner_mul {d : ℕ} {e : EuclideanSpace ℝ (Fin (d + 1))} (he : ‖e‖ = 1)
    {g : EuclideanSpace ℝ (Fin (d + 1)) → ℝ} (hg : ContDiffOn ℝ ∞ (homExt g) {0}ᶜ) :
    ∫ ξ, gradNormSq (homExt fun ζ => ⟪ζ, e⟫ * g ζ) ξ
        ∂(sphereMeasure (EuclideanSpace ℝ (Fin (d + 1))))
      = -(∫ ξ, ⟪(ξ : EuclideanSpace ℝ (Fin (d + 1))), e⟫ ^ 2 * (g ξ * Δ (homExt g) ξ)
          ∂(sphereMeasure (EuclideanSpace ℝ (Fin (d + 1)))))
        + ∫ ξ, (1 - ⟪(ξ : EuclideanSpace ℝ (Fin (d + 1))), e⟫ ^ 2) * g ξ ^ 2
          ∂(sphereMeasure (EuclideanSpace ℝ (Fin (d + 1)))) := by
  sorry

/-- Two functions that agree on the sphere have the same Dirichlet density on the sphere. -/
theorem gradNormSq_homExt_congr {d : ℕ} {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F]
    {f g : EuclideanSpace ℝ (Fin (d + 1)) → F}
    (h : ∀ ξ ∈ sphere (0 : EuclideanSpace ℝ (Fin (d + 1))) 1, f ξ = g ξ)
    {ξ : EuclideanSpace ℝ (Fin (d + 1))} (hξ : ξ ∈ sphere (0 : EuclideanSpace ℝ (Fin (d + 1))) 1) :
    gradNormSq (homExt f) ξ = gradNormSq (homExt g) ξ := by
  have hne : ξ ≠ 0 := by
    intro h0
    rw [h0, mem_sphere_zero_iff_norm, norm_zero] at hξ
    exact zero_ne_one hξ
  have hev : homExt f =ᶠ[nhds ξ] homExt g := by
    filter_upwards [isOpen_compl_singleton.mem_nhds hne] with x hx
    refine h _ ?_
    rw [mem_sphere_zero_iff_norm, norm_smul, norm_inv, norm_norm,
      inv_mul_cancel₀ (norm_ne_zero_iff.mpr hx)]
  simp only [gradNormSq, hev.fderiv_eq]

/-- **The energy identity of the ladder** (`main.tex` lines 593–598, summed over the basis): if
`x P = G + Q` on the sphere with `P`, `G`, `Q` harmonic of degrees `l + 1`, `l + 2`, `l`, then
`(2 l + d + 3) ∫ G² = ∫ P² + (2 l + d - 1) ∫ Q²`. -/
theorem sphere_ladder_identity {d l : ℕ} {e : EuclideanSpace ℝ (Fin (d + 1))} (he : ‖e‖ = 1)
    {P G Q : MvPolynomial (Fin (d + 1)) ℝ} (hP : P.IsHomogeneous (l + 1))
    (hP' : (∑ i, (MvPolynomial.pderiv i) ((MvPolynomial.pderiv i) P)) = 0)
    (hG : G.IsHomogeneous (l + 2))
    (hG' : (∑ i, (MvPolynomial.pderiv i) ((MvPolynomial.pderiv i) G)) = 0)
    (hQ : Q.IsHomogeneous l)
    (hQ' : (∑ i, (MvPolynomial.pderiv i) ((MvPolynomial.pderiv i) Q)) = 0)
    (hPGQ : ∀ ξ ∈ sphere (0 : EuclideanSpace ℝ (Fin (d + 1))) 1,
      ⟪ξ, e⟫ * MvPolynomial.eval (fun i => ξ i) P
        = MvPolynomial.eval (fun i => ξ i) G + MvPolynomial.eval (fun i => ξ i) Q) :
    (2 * (l : ℝ) + d + 3) * ∫ ξ, MvPolynomial.eval
          (fun i => (ξ : EuclideanSpace ℝ (Fin (d + 1))) i) G ^ 2
          ∂(sphereMeasure (EuclideanSpace ℝ (Fin (d + 1))))
      = (∫ ξ, MvPolynomial.eval (fun i => (ξ : EuclideanSpace ℝ (Fin (d + 1))) i) P ^ 2
          ∂(sphereMeasure (EuclideanSpace ℝ (Fin (d + 1)))))
        + (2 * (l : ℝ) + d - 1) * ∫ ξ, MvPolynomial.eval
          (fun i => (ξ : EuclideanSpace ℝ (Fin (d + 1))) i) Q ^ 2
          ∂(sphereMeasure (EuclideanSpace ℝ (Fin (d + 1)))) := by
  obtain ⟨p, hp⟩ : ∃ p : EuclideanSpace ℝ (Fin (d + 1)) → ℝ,
    p = fun x => MvPolynomial.eval (fun i => x i) P := ⟨_, rfl⟩
  obtain ⟨g, hg⟩ : ∃ g : EuclideanSpace ℝ (Fin (d + 1)) → ℝ,
    g = fun x => MvPolynomial.eval (fun i => x i) G := ⟨_, rfl⟩
  obtain ⟨q, hq⟩ : ∃ q : EuclideanSpace ℝ (Fin (d + 1)) → ℝ,
    q = fun x => MvPolynomial.eval (fun i => x i) Q := ⟨_, rfl⟩
  have sp : ContDiffOn ℝ ∞ (homExt p) {0}ᶜ := hp ▸ contDiffOn_homExt_evalPoly d P
  have sg : ContDiffOn ℝ ∞ (homExt g) {0}ᶜ := hg ▸ contDiffOn_homExt_evalPoly d G
  have sq' : ContDiffOn ℝ ∞ (homExt q) {0}ᶜ := hq ▸ contDiffOn_homExt_evalPoly d Q
  have cp : Continuous fun ξ : sphere (0 : EuclideanSpace ℝ (Fin (d + 1))) 1 => p ξ :=
    continuous_sphere_restrict sp.continuousOn
  have cg : Continuous fun ξ : sphere (0 : EuclideanSpace ℝ (Fin (d + 1))) 1 => g ξ :=
    continuous_sphere_restrict sg.continuousOn
  have cq : Continuous fun ξ : sphere (0 : EuclideanSpace ℝ (Fin (d + 1))) 1 => q ξ :=
    continuous_sphere_restrict sq'.continuousOn
  have cx : Continuous fun ξ : sphere (0 : EuclideanSpace ℝ (Fin (d + 1))) 1 =>
      ⟪(ξ : EuclideanSpace ℝ (Fin (d + 1))), e⟫ := continuous_subtype_val.inner continuous_const
  have I : ∀ f : sphere (0 : EuclideanSpace ℝ (Fin (d + 1))) 1 → ℝ, Continuous f →
      Integrable f (sphereMeasure (EuclideanSpace ℝ (Fin (d + 1)))) := fun f hf =>
    integrable_sphere_of_continuous d f hf
  have Igg : Integrable (fun ξ : sphere (0 : EuclideanSpace ℝ (Fin (d + 1))) 1 => g ξ ^ 2)
      (sphereMeasure (EuclideanSpace ℝ (Fin (d + 1)))) := I _ (cg.pow 2)
  have Iqq : Integrable (fun ξ : sphere (0 : EuclideanSpace ℝ (Fin (d + 1))) 1 => q ξ ^ 2)
      (sphereMeasure (EuclideanSpace ℝ (Fin (d + 1)))) := I _ (cq.pow 2)
  have Igq : Integrable (fun ξ : sphere (0 : EuclideanSpace ℝ (Fin (d + 1))) 1 => g ξ * q ξ)
      (sphereMeasure (EuclideanSpace ℝ (Fin (d + 1)))) := I _ (cg.mul cq)
  have Ipp : Integrable (fun ξ : sphere (0 : EuclideanSpace ℝ (Fin (d + 1))) 1 => p ξ ^ 2)
      (sphereMeasure (EuclideanSpace ℝ (Fin (d + 1)))) := I _ (cp.pow 2)
  have Is : ∀ a b : ℝ, Integrable (fun ξ : sphere (0 : EuclideanSpace ℝ (Fin (d + 1))) 1 =>
      a * g ξ ^ 2 + b * q ξ ^ 2) (sphereMeasure (EuclideanSpace ℝ (Fin (d + 1)))) := fun a b =>
    (Igg.const_mul a).add (Iqq.const_mul b)
  have Is' : Integrable (fun ξ : sphere (0 : EuclideanSpace ℝ (Fin (d + 1))) 1 =>
      g ξ ^ 2 + q ξ ^ 2) (sphereMeasure (EuclideanSpace ℝ (Fin (d + 1)))) := Igg.add Iqq
  have Ixp : Integrable (fun ξ : sphere (0 : EuclideanSpace ℝ (Fin (d + 1))) 1 =>
      ⟪(ξ : EuclideanSpace ℝ (Fin (d + 1))), e⟫ ^ 2 * p ξ ^ 2)
      (sphereMeasure (EuclideanSpace ℝ (Fin (d + 1)))) := I _ ((cx.pow 2).mul (cp.pow 2))
  have hne : ∀ ξ : sphere (0 : EuclideanSpace ℝ (Fin (d + 1))) 1,
      (ξ : EuclideanSpace ℝ (Fin (d + 1))) ≠ 0 := fun ξ => ne_zero_of_mem_unit_sphere ξ
  -- orthogonality of `G` and `Q`
  have hgq : ∫ ξ : sphere (0 : EuclideanSpace ℝ (Fin (d + 1))) 1, g ξ * q ξ
      ∂(sphereMeasure (EuclideanSpace ℝ (Fin (d + 1)))) = 0 := by
    rw [hg, hq]
    exact harmonicPoly_integral_orthogonal d (by omega) G Q hG hG' hQ hQ'
  -- the energy of `G + Q`
  have e1 : ∫ ξ : sphere (0 : EuclideanSpace ℝ (Fin (d + 1))) 1,
        gradNormSq (homExt fun ζ => g ζ + q ζ) ξ ∂(sphereMeasure (EuclideanSpace ℝ (Fin (d + 1))))
      = sphericalEigenvalue d (l + 2) * (∫ ξ : sphere (0 : EuclideanSpace ℝ (Fin (d + 1))) 1,
          g ξ ^ 2 ∂(sphereMeasure (EuclideanSpace ℝ (Fin (d + 1)))))
        + sphericalEigenvalue d l * ∫ ξ : sphere (0 : EuclideanSpace ℝ (Fin (d + 1))) 1,
          q ξ ^ 2 ∂(sphereMeasure (EuclideanSpace ℝ (Fin (d + 1)))) := by
    have hs : ContDiffOn ℝ ∞ (homExt fun ζ => g ζ + q ζ) {0}ᶜ := sg.add sq'
    have hgr := sphere_green_identity d (fun ζ => g ζ + q ζ) (fun ζ => g ζ + q ζ) hs hs
    simp only [gradInner_self] at hgr
    rw [hgr, ← integral_neg, ← integral_const_mul, ← integral_const_mul,
      ← integral_add (Igg.const_mul _) (Iqq.const_mul _)]
    have e2 : ∀ ξ : sphere (0 : EuclideanSpace ℝ (Fin (d + 1))) 1,
        -⟪Δ (homExt fun ζ => g ζ + q ζ) ξ, g ξ + q ξ⟫
          = (sphericalEigenvalue d (l + 2) * g ξ ^ 2 + sphericalEigenvalue d l * q ξ ^ 2)
            + (sphericalEigenvalue d (l + 2) + sphericalEigenvalue d l) * (g ξ * q ξ) := by
      intro ξ
      have h1 : Δ (homExt fun ζ => g ζ + q ζ) (ξ : EuclideanSpace ℝ (Fin (d + 1)))
          = Δ (homExt g) ξ + Δ (homExt q) ξ := by
        have hfun : (homExt fun ζ => g ζ + q ζ) = homExt g + homExt q := rfl
        rw [hfun]
        have hn := isOpen_compl_singleton.mem_nhds (hne ξ)
        exact ContDiffAt.laplacian_add
          ((sg.contDiffAt hn).of_le (by norm_cast))
          ((sq'.contDiffAt hn).of_le (by norm_cast))
      rw [h1, hg, hq, laplacian_homExt_harmonicPoly d (l + 2) G hG hG' ξ ξ.2,
        laplacian_homExt_harmonicPoly d l Q hQ hQ' ξ ξ.2, real_inner_eq_re_inner]
      simp only [RCLike.inner_apply, conj_trivial, RCLike.re_to_real]
      ring
    simp only [e2]
    rw [integral_add (Is _ _)
      (Igq.const_mul _), integral_const_mul, hgq, mul_zero, add_zero]
  -- the same energy as that of `x P`
  have e3 : ∫ ξ : sphere (0 : EuclideanSpace ℝ (Fin (d + 1))) 1,
        gradNormSq (homExt fun ζ => g ζ + q ζ) ξ ∂(sphereMeasure (EuclideanSpace ℝ (Fin (d + 1))))
      = ∫ ξ : sphere (0 : EuclideanSpace ℝ (Fin (d + 1))) 1,
        gradNormSq (homExt fun ζ => ⟪ζ, e⟫ * p ζ) ξ
          ∂(sphereMeasure (EuclideanSpace ℝ (Fin (d + 1)))) := by
    refine integral_congr_ae (Filter.Eventually.of_forall fun ξ => ?_)
    refine gradNormSq_homExt_congr (fun ζ hζ => ?_) ξ.2
    rw [hp, hg, hq]
    exact (hPGQ ζ hζ).symm
  rw [sphere_energy_inner_mul he sp] at e3
  -- `∫ x² P² = ∫ G² + ∫ Q²`
  have e4 : ∫ ξ : sphere (0 : EuclideanSpace ℝ (Fin (d + 1))) 1,
        ⟪(ξ : EuclideanSpace ℝ (Fin (d + 1))), e⟫ ^ 2 * p ξ ^ 2
          ∂(sphereMeasure (EuclideanSpace ℝ (Fin (d + 1))))
      = (∫ ξ : sphere (0 : EuclideanSpace ℝ (Fin (d + 1))) 1,
          g ξ ^ 2 ∂(sphereMeasure (EuclideanSpace ℝ (Fin (d + 1)))))
        + ∫ ξ : sphere (0 : EuclideanSpace ℝ (Fin (d + 1))) 1,
          q ξ ^ 2 ∂(sphereMeasure (EuclideanSpace ℝ (Fin (d + 1)))) := by
    have h1 : ∀ ξ : sphere (0 : EuclideanSpace ℝ (Fin (d + 1))) 1,
        ⟪(ξ : EuclideanSpace ℝ (Fin (d + 1))), e⟫ ^ 2 * p ξ ^ 2
          = (g ξ ^ 2 + q ξ ^ 2) + 2 * (g ξ * q ξ) := by
      intro ξ
      have h2 : ⟪(ξ : EuclideanSpace ℝ (Fin (d + 1))), e⟫ * p ξ = g ξ + q ξ := by
        rw [hp, hg, hq]
        exact hPGQ ξ ξ.2
      rw [← mul_pow, h2]
      ring
    simp only [h1]
    rw [integral_add Is' (Igq.const_mul _),
      integral_add Igg Iqq, integral_const_mul, hgq, mul_zero, add_zero]
  have e5 : ∫ ξ : sphere (0 : EuclideanSpace ℝ (Fin (d + 1))) 1,
        ⟪(ξ : EuclideanSpace ℝ (Fin (d + 1))), e⟫ ^ 2 * (p ξ * Δ (homExt p) ξ)
          ∂(sphereMeasure (EuclideanSpace ℝ (Fin (d + 1))))
      = -(sphericalEigenvalue d (l + 1)) * ∫ ξ : sphere (0 : EuclideanSpace ℝ (Fin (d + 1))) 1,
        ⟪(ξ : EuclideanSpace ℝ (Fin (d + 1))), e⟫ ^ 2 * p ξ ^ 2
          ∂(sphereMeasure (EuclideanSpace ℝ (Fin (d + 1)))) := by
    rw [← integral_const_mul]
    refine integral_congr_ae (Filter.Eventually.of_forall fun ξ => ?_)
    simp only
    rw [hp, laplacian_homExt_harmonicPoly d (l + 1) P hP hP' ξ ξ.2]
    ring
  have e6 : ∫ ξ : sphere (0 : EuclideanSpace ℝ (Fin (d + 1))) 1,
        (1 - ⟪(ξ : EuclideanSpace ℝ (Fin (d + 1))), e⟫ ^ 2) * p ξ ^ 2
          ∂(sphereMeasure (EuclideanSpace ℝ (Fin (d + 1))))
      = (∫ ξ : sphere (0 : EuclideanSpace ℝ (Fin (d + 1))) 1, p ξ ^ 2
          ∂(sphereMeasure (EuclideanSpace ℝ (Fin (d + 1)))))
        - ∫ ξ : sphere (0 : EuclideanSpace ℝ (Fin (d + 1))) 1,
          ⟪(ξ : EuclideanSpace ℝ (Fin (d + 1))), e⟫ ^ 2 * p ξ ^ 2
          ∂(sphereMeasure (EuclideanSpace ℝ (Fin (d + 1)))) := by
    rw [← integral_sub Ipp Ixp]
    refine integral_congr_ae (Filter.Eventually.of_forall fun ξ => ?_)
    simp only
    ring
  rw [e1, e5, e6, e4] at e3
  have g1 : ∫ ξ : sphere (0 : EuclideanSpace ℝ (Fin (d + 1))) 1, MvPolynomial.eval
      (fun i => (ξ : EuclideanSpace ℝ (Fin (d + 1))) i) G ^ 2
      ∂(sphereMeasure (EuclideanSpace ℝ (Fin (d + 1))))
      = ∫ ξ : sphere (0 : EuclideanSpace ℝ (Fin (d + 1))) 1, g ξ ^ 2
        ∂(sphereMeasure (EuclideanSpace ℝ (Fin (d + 1)))) := by rw [hg]
  have g2 : ∫ ξ : sphere (0 : EuclideanSpace ℝ (Fin (d + 1))) 1, MvPolynomial.eval
      (fun i => (ξ : EuclideanSpace ℝ (Fin (d + 1))) i) Q ^ 2
      ∂(sphereMeasure (EuclideanSpace ℝ (Fin (d + 1))))
      = ∫ ξ : sphere (0 : EuclideanSpace ℝ (Fin (d + 1))) 1, q ξ ^ 2
        ∂(sphereMeasure (EuclideanSpace ℝ (Fin (d + 1)))) := by rw [hq]
  have g3 : ∫ ξ : sphere (0 : EuclideanSpace ℝ (Fin (d + 1))) 1, MvPolynomial.eval
      (fun i => (ξ : EuclideanSpace ℝ (Fin (d + 1))) i) P ^ 2
      ∂(sphereMeasure (EuclideanSpace ℝ (Fin (d + 1))))
      = ∫ ξ : sphere (0 : EuclideanSpace ℝ (Fin (d + 1))) 1, p ξ ^ 2
        ∂(sphereMeasure (EuclideanSpace ℝ (Fin (d + 1)))) := by rw [hp]
  rw [g1, g2, g3]
  unfold sphericalEigenvalue at e3
  push_cast at e3
  linarith

/-- `sphereMul` is symmetric. -/
theorem sphereMul_symm (d : ℕ) (e : EuclideanSpace ℝ (Fin (d + 1)))
    (φ ψ : Lp ℝ 2 (sphereMeasure (EuclideanSpace ℝ (Fin (d + 1))))) :
    ⟪sphereMul d e φ, ψ⟫ = ⟪φ, sphereMul d e ψ⟫ := by
  rw [inner_eq_integral_of_aeeq _ _ (coeFn_sphereMul d e φ) Filter.EventuallyEq.rfl,
    inner_eq_integral_of_aeeq _ _ Filter.EventuallyEq.rfl (coeFn_sphereMul d e ψ)]
  refine integral_congr_ae (Filter.Eventually.of_forall fun ξ => ?_)
  simp only
  ring

/-- `sphereMul` is a contraction for a unit vector. -/
theorem norm_sphereMul_le {d : ℕ} {e : EuclideanSpace ℝ (Fin (d + 1))} (he : ‖e‖ = 1)
    (φ : Lp ℝ 2 (sphereMeasure (EuclideanSpace ℝ (Fin (d + 1))))) :
    ‖sphereMul d e φ‖ ≤ ‖φ‖ := by
  sorry

/-- Degree zero of the ladder: `x · const` is a linear form and `(d + 1) ∫ x² = 1`. -/
theorem sphereMul_mem_of_zero {d : ℕ} {e : EuclideanSpace ℝ (Fin (d + 1))} (he : ‖e‖ = 1)
    {φ : Lp ℝ 2 (sphereMeasure (EuclideanSpace ℝ (Fin (d + 1))))}
    (hφ : φ ∈ sphericalHarmonic d 0) :
    sphereMul d e φ ∈ sphericalHarmonic d 1 ∧
      ((d : ℝ) + 1) * ‖sphereMul d e φ‖ ^ 2 = ‖φ‖ ^ 2 := by
  sorry

/-- The restriction of a harmonic homogeneous polynomial of degree `j`, as an element of
`sphericalHarmonic d j`. -/
theorem exists_mem_of_harmonicPoly {d j : ℕ} {P : MvPolynomial (Fin (d + 1)) ℝ}
    (hP : P.IsHomogeneous j)
    (hP' : (∑ i, (MvPolynomial.pderiv i) ((MvPolynomial.pderiv i) P)) = 0) :
    ∃ φ ∈ sphericalHarmonic d j, φ =ᵐ[sphereMeasure (EuclideanSpace ℝ (Fin (d + 1)))]
      fun ξ => MvPolynomial.eval (fun i => (ξ : EuclideanSpace ℝ (Fin (d + 1))) i) P := by
  sorry

/-- Degree `l + 1` of the ladder. -/
theorem sphereMul_mem_of_succ {d : ℕ} {e : EuclideanSpace ℝ (Fin (d + 1))} (he : ‖e‖ = 1) (l : ℕ)
    {φ : Lp ℝ 2 (sphereMeasure (EuclideanSpace ℝ (Fin (d + 1))))}
    (hφ : φ ∈ sphericalHarmonic d (l + 1)) :
    ∃ p ∈ sphericalHarmonic d (l + 2), ∃ q ∈ sphericalHarmonic d l, sphereMul d e φ = p + q ∧
      (2 * (l : ℝ) + d + 3) * ‖p‖ ^ 2 = ‖φ‖ ^ 2 + (2 * (l : ℝ) + d - 1) * ‖q‖ ^ 2 := by
  have hn : ∀ (χ : Lp ℝ 2 (sphereMeasure (EuclideanSpace ℝ (Fin (d + 1)))))
      (R : MvPolynomial (Fin (d + 1)) ℝ), χ =ᵐ[sphereMeasure (EuclideanSpace ℝ (Fin (d + 1)))]
        (fun ξ => MvPolynomial.eval (fun i => (ξ : EuclideanSpace ℝ (Fin (d + 1))) i) R) →
      ‖χ‖ ^ 2 = ∫ ξ, MvPolynomial.eval (fun i => (ξ : EuclideanSpace ℝ (Fin (d + 1))) i) R ^ 2
        ∂(sphereMeasure (EuclideanSpace ℝ (Fin (d + 1)))) := by
    intro χ R hχ
    rw [← real_inner_self_eq_norm_sq, inner_eq_integral_of_aeeq _ _ hχ hχ]
    exact integral_congr_ae (Filter.Eventually.of_forall fun ξ => (sq _).symm)
  obtain ⟨P, hP, hP', hφP⟩ := exists_harmonicPoly_of_mem hφ
  obtain ⟨G, Q, hG, hG', hQ, hQ', hPGQ⟩ := exists_inner_mul_harmonicPoly e hP hP'
  obtain ⟨p, hp, hpG⟩ := exists_mem_of_harmonicPoly hG hG'
  obtain ⟨q, hq, hqQ⟩ := exists_mem_of_harmonicPoly hQ hQ'
  have hS : ∀ ξ ∈ sphere (0 : EuclideanSpace ℝ (Fin (d + 1))) 1,
      ⟪ξ, e⟫ * MvPolynomial.eval (fun i => ξ i) P
        = MvPolynomial.eval (fun i => ξ i) G + MvPolynomial.eval (fun i => ξ i) Q := by
    intro ξ hξ
    rw [hPGQ ξ, mem_sphere_zero_iff_norm.mp hξ, one_pow, one_mul]
  refine ⟨p, hp, q, hq, ?_, ?_⟩
  · refine Lp.ext ?_
    filter_upwards [coeFn_sphereMul d e φ, hφP, hpG, hqQ, Lp.coeFn_add p q] with ξ h1 h2 h3 h4 h5
    rw [h1, h2, h5, Pi.add_apply, h3, h4]
    exact hS ξ ξ.2
  · rw [hn p G hpG, hn φ P hφP, hn q Q hqQ]
    exact sphere_ladder_identity he hP hP' hG hG' hQ hQ' hS

/-- **Multiplication by `x = ⟨ξ, e⟩` is a ladder** for the spherical harmonics of `S^d`
(`main.tex` lines 576–599). -/
theorem sphere_harmonicLadder {d : ℕ} {e : EuclideanSpace ℝ (Fin (d + 1))} (he : ‖e‖ = 1) :
    HarmonicLadder d (sphericalHarmonic d) (sphereMul d e) where
  orthogonal _ _ hij φ hφ ψ hψ :=
    sphericalHarmonic_orthogonalFamily d hij ⟨φ, hφ⟩ ⟨ψ, hψ⟩
  symm := sphereMul_symm d e
  norm_le := norm_sphereMul_le he
  zero _ hφ := sphereMul_mem_of_zero he hφ
  succ l _ hφ := sphereMul_mem_of_succ he l hφ

end HarmonicMap
