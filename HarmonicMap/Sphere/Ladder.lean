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
  sorry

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
