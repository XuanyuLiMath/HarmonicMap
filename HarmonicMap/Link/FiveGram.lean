module

public import HarmonicMap.Link.JacobiBilin
public import HarmonicMap.Link.Stress

/-!
# The entries of the two Gram matrices

`main.tex` lines 493–503 before division by `c`: the Cauchy–Schwarz inequality for `H` on the pair
`Z_a, W_b`, the one for the weight `|∇u|²` on the pair `⟨ξ, a⟩, b · u`, and `∑ |Z_{e_i}|² = E`.
-/

open MeasureTheory Metric
open scoped ContDiff RealInnerProductSpace

@[expose] public section

namespace HarmonicMap

section General

variable {d k : ℕ} {u : EuclideanSpace ℝ (Fin (d + 1)) → EuclideanSpace ℝ (Fin (k + 1))}

/-- The squared Hilbert–Schmidt norm of `L`, computed in an orthonormal source basis `e`, equals
the sum over the standard orthonormal target basis of the adjoint's images: `∑ᵢ ‖L eᵢ‖² =
∑ₚ ‖L* cₚ‖²`. The right-hand side is independent of `e`, so `∑ᵢ ‖L eᵢ‖²` does not depend on the
orthonormal source basis. -/
private theorem sum_sq_norm_apply_eq_sum_adjoint
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F] [FiniteDimensional ℝ F]
    {ι : Type*} [Fintype ι] (L : E →L[ℝ] F) (e : OrthonormalBasis ι ℝ E) :
    ∑ i, ‖L (e i)‖ ^ 2
      = ∑ p, ‖ContinuousLinearMap.adjoint L (stdOrthonormalBasis ℝ F p)‖ ^ 2 := by
  have step1 : ∀ i, ‖L (e i)‖ ^ 2
      = ∑ p, ⟪L (e i), (stdOrthonormalBasis ℝ F) p⟫ ^ 2 := fun i =>
    ((stdOrthonormalBasis ℝ F).sum_sq_inner_left (L (e i))).symm
  simp_rw [step1]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun p _ => ?_
  rw [← e.sum_sq_inner_right (ContinuousLinearMap.adjoint L (stdOrthonormalBasis ℝ F p))]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [ContinuousLinearMap.adjoint_inner_right]

/-- The first identity of `eq:totals` (`main.tex` line 472): `∑ ∫ |Z_{e_i}|² = E` over an
orthonormal source basis. -/
theorem sum_integral_normSq_conformalField {ι : Type*} [Fintype ι]
    (hu : ContDiffOn ℝ ∞ (homExt u) {0}ᶜ)
    (e : OrthonormalBasis ι ℝ (EuclideanSpace ℝ (Fin (d + 1)))) :
    ∑ i, ∫ ξ, ‖conformalField u (e i) ξ‖ ^ 2
        ∂(sphereMeasure (EuclideanSpace ℝ (Fin (d + 1))))
      = ∫ ξ, gradNormSq (homExt u) ξ ∂(sphereMeasure (EuclideanSpace ℝ (Fin (d + 1)))) := by
  -- Each summand is integrable: `Z_{e_i}` is smooth off the origin, hence `‖Z_{e_i}‖²` is
  -- continuous on `{0}ᶜ`, so its restriction to the compact sphere is integrable.
  have hint : ∀ i, Integrable
      (fun ξ : sphere (0 : EuclideanSpace ℝ (Fin (d + 1))) 1 =>
        ‖conformalField u (e i) (ξ : EuclideanSpace ℝ (Fin (d + 1)))‖ ^ 2)
      (sphereMeasure (EuclideanSpace ℝ (Fin (d + 1)))) := fun i =>
    integrable_sphere_of_continuousOn d (fun x => ‖conformalField u (e i) x‖ ^ 2)
      ((contDiffOn_conformalField hu (e i)).continuousOn.norm.pow 2)
  -- Pointwise, `∑ᵢ ‖Z_{e_i} ξ‖² = ∑ᵢ ‖D(homExt u)(ξ) eᵢ‖² = |∇(homExt u)(ξ)|²`, since the squared
  -- Hilbert–Schmidt norm of `D(homExt u)(ξ)` does not depend on the orthonormal source basis.
  have hpt : ∀ ξ : sphere (0 : EuclideanSpace ℝ (Fin (d + 1))) 1,
      ∑ i, ‖conformalField u (e i) (ξ : EuclideanSpace ℝ (Fin (d + 1)))‖ ^ 2
        = gradNormSq (homExt u) (ξ : EuclideanSpace ℝ (Fin (d + 1))) := fun ξ => by
    have h := sum_sq_norm_apply_eq_sum_adjoint
      (fderiv ℝ (homExt u) (ξ : EuclideanSpace ℝ (Fin (d + 1)))) e
    have h' := sum_sq_norm_apply_eq_sum_adjoint
      (fderiv ℝ (homExt u) (ξ : EuclideanSpace ℝ (Fin (d + 1))))
      (stdOrthonormalBasis ℝ (EuclideanSpace ℝ (Fin (d + 1))))
    simp only [conformalField, gradNormSq]
    rw [h, h']
  -- Swap the finite sum with the integral, then rewrite the integrand pointwise.
  have hswap : ∑ i, ∫ ξ, ‖conformalField u (e i) ξ‖ ^ 2
        ∂(sphereMeasure (EuclideanSpace ℝ (Fin (d + 1))))
      = ∫ ξ, ∑ i, ‖conformalField u (e i) (ξ : EuclideanSpace ℝ (Fin (d + 1)))‖ ^ 2
        ∂(sphereMeasure (EuclideanSpace ℝ (Fin (d + 1)))) :=
    (MeasureTheory.integral_finsetSum Finset.univ fun i _ => hint i).symm
  rw [hswap]
  exact integral_congr_ae (Filter.Eventually.of_forall hpt)

/-- Weighted Cauchy–Schwarz on the sphere for two functions. -/
theorem sphere_sq_integral_mul_mul_le {w f g : sphere (0 : EuclideanSpace ℝ (Fin (d + 1))) 1 → ℝ}
    (hw : Continuous w) (hf : Continuous f) (hg : Continuous g) (hw0 : ∀ ξ, 0 ≤ w ξ) :
    (∫ ξ, w ξ * (f ξ * g ξ) ∂(sphereMeasure (EuclideanSpace ℝ (Fin (d + 1))))) ^ 2
      ≤ (∫ ξ, w ξ * f ξ ^ 2 ∂(sphereMeasure (EuclideanSpace ℝ (Fin (d + 1)))))
        * ∫ ξ, w ξ * g ξ ^ 2 ∂(sphereMeasure (EuclideanSpace ℝ (Fin (d + 1)))) := by
  set μ := sphereMeasure (EuclideanSpace ℝ (Fin (d + 1))) with hμ
  -- The three weighted products are continuous on the compact sphere, hence integrable.
  have hint1 : Integrable (fun ξ => w ξ * f ξ ^ 2) μ := by
    rw [hμ]; exact integrable_sphere_of_continuous d _ (hw.mul (hf.pow 2))
  have hint2 : Integrable (fun ξ => w ξ * (f ξ * g ξ)) μ := by
    rw [hμ]; exact integrable_sphere_of_continuous d _ (hw.mul (hf.mul hg))
  have hint3 : Integrable (fun ξ => w ξ * g ξ ^ 2) μ := by
    rw [hμ]; exact integrable_sphere_of_continuous d _ (hw.mul (hg.pow 2))
  -- For each `x`, the integral of `w (f - x g)²` is the quadratic `(∫ w g²) x² - 2 (∫ w f g) x +
  -- (∫ w f²)`, and it is `≥ 0` since the integrand is non-negative.
  have hquad : ∀ x : ℝ, 0 ≤ (∫ ξ, w ξ * g ξ ^ 2 ∂μ) * (x * x)
      + (-2 * ∫ ξ, w ξ * (f ξ * g ξ) ∂μ) * x + ∫ ξ, w ξ * f ξ ^ 2 ∂μ := by
    intro x
    have hnn : 0 ≤ ∫ ξ, w ξ * (f ξ - x * g ξ) ^ 2 ∂μ :=
      integral_nonneg fun ξ => mul_nonneg (hw0 ξ) (sq_nonneg _)
    have hpt : (fun ξ => w ξ * (f ξ - x * g ξ) ^ 2)
        = fun ξ => w ξ * f ξ ^ 2 - 2 * x * (w ξ * (f ξ * g ξ))
          + x ^ 2 * (w ξ * g ξ ^ 2) := funext fun ξ => by ring
    have e1 : (∫ ξ, w ξ * (f ξ - x * g ξ) ^ 2 ∂μ)
        = (∫ ξ, w ξ * f ξ ^ 2 - 2 * x * (w ξ * (f ξ * g ξ)) ∂μ)
          + ∫ ξ, x ^ 2 * (w ξ * g ξ ^ 2) ∂μ := by
      rw [hpt]
      exact integral_add (hint1.sub (hint2.const_mul (2 * x))) (hint3.const_mul (x ^ 2))
    have e2 : (∫ ξ, w ξ * f ξ ^ 2 - 2 * x * (w ξ * (f ξ * g ξ)) ∂μ)
        = (∫ ξ, w ξ * f ξ ^ 2 ∂μ) - ∫ ξ, 2 * x * (w ξ * (f ξ * g ξ)) ∂μ :=
      integral_sub hint1 (hint2.const_mul (2 * x))
    have key : (∫ ξ, w ξ * (f ξ - x * g ξ) ^ 2 ∂μ)
        = (∫ ξ, w ξ * g ξ ^ 2 ∂μ) * (x * x)
          + (-2 * ∫ ξ, w ξ * (f ξ * g ξ) ∂μ) * x + ∫ ξ, w ξ * f ξ ^ 2 ∂μ := by
      rw [e1, e2, integral_const_mul, integral_const_mul]
      ring
    rw [key] at hnn
    exact hnn
  -- A non-negative quadratic has non-positive discriminant.
  have hdisc := discrim_le_zero hquad
  rw [discrim] at hdisc
  nlinarith [hdisc]

/-- The Gram determinant of `⟨ξ, a⟩, b · u` for the weight `|∇u|²` (`main.tex` lines 496–502). -/
theorem energy_gram_le (hu : IsSmoothLink d k u)
    (hharm : IsHarmonicMapOn (homExt u) (sphere 0 1)) (a : EuclideanSpace ℝ (Fin (d + 1)))
    (b : EuclideanSpace ℝ (Fin (k + 1))) :
    ((d : ℝ) / (d + 1) * ⟪firstHarmonic u a, b⟫) ^ 2
      ≤ (∫ ξ, gradNormSq (homExt u) ξ * ⟪(ξ : EuclideanSpace ℝ (Fin (d + 1))), a⟫ ^ 2
            ∂(sphereMeasure (EuclideanSpace ℝ (Fin (d + 1)))))
        * ∫ ξ, gradNormSq (homExt u) ξ * ⟪b, u ξ⟫ ^ 2
            ∂(sphereMeasure (EuclideanSpace ℝ (Fin (d + 1)))) := by
  have hne : ∀ ξ : sphere (0 : EuclideanSpace ℝ (Fin (d + 1))) 1,
      (ξ : EuclideanSpace ℝ (Fin (d + 1))) ∈ ({0}ᶜ : Set (EuclideanSpace ℝ (Fin (d + 1)))) :=
    fun ξ => by simpa using ne_zero_of_mem_unit_sphere ξ
  have hw : Continuous fun ξ : sphere (0 : EuclideanSpace ℝ (Fin (d + 1))) 1 =>
      gradNormSq (homExt u) ξ :=
    (contDiffOn_gradNormSq hu.contDiffOn isOpen_compl_singleton).continuousOn.comp_continuous
      continuous_subtype_val hne
  have hc : Continuous fun ξ : sphere (0 : EuclideanSpace ℝ (Fin (d + 1))) 1 => u ξ :=
    continuous_sphere_restrict hu.contDiffOn.continuousOn
  have h := sphere_sq_integral_mul_mul_le hw
    (continuous_subtype_val.inner (continuous_const (y := a)) : Continuous fun
      ξ : sphere (0 : EuclideanSpace ℝ (Fin (d + 1))) 1 =>
        ⟪(ξ : EuclideanSpace ℝ (Fin (d + 1))), a⟫)
    ((continuous_const (y := b)).inner hc) fun ξ => by
      unfold gradNormSq
      positivity
  rw [← integral_gradNormSq_mul_inner_mul_inner hu hharm a b]
  refine le_trans (le_of_eq ?_) h
  congr 1
  refine integral_congr_ae (Filter.Eventually.of_forall fun ξ => ?_)
  simp only
  rw [real_inner_comm b (u ξ)]
  ring

end General

/-- The Gram determinant of `Z_a, W_b` for `H` on `S⁵`, where `δ = h - d + 2 = 1`
(`main.tex` lines 447 and 495–500). -/
theorem jacobi_gram_le_d5 {u : EuclideanSpace ℝ (Fin 6) → EuclideanSpace ℝ (Fin 6)}
    (hu : IsStableLink 5 5 u) (a b : EuclideanSpace ℝ (Fin 6)) :
    (5 / 6 * ⟪firstHarmonic u a, b⟫) ^ 2
      ≤ (∫ ξ, ‖conformalField u a ξ‖ ^ 2 ∂(sphereMeasure (EuclideanSpace ℝ (Fin 6))))
        * shiftedJacobiForm (hShift 5) u (linkTestField u b) := by
  have hs := hu.toIsSmoothLink
  have hsh : hShift 5 = (4 : ℝ) := by
    rw [hShift]
    norm_num
  have hZ := conformalField_isLinkVariation (d := 5) (k := 5) hs a
  have hJ := sq_sum_shiftedJacobiBilin_le (d := 5) (k := 5) (ι := Unit) hs.contDiffOn hu.stable
    (V := fun _ => conformalField u a) (W := fun _ => linkTestField u b) (fun _ => hZ)
    fun _ => linkTestField_isLinkVariation (d := 5) (k := 5) u hs b
  simp only [Finset.univ_unique, Finset.sum_singleton] at hJ
  rw [shiftedJacobiBilin_conformalField_linkTestField (d := 5) (k := 5) (by norm_num) hs
      hu.harmonic, ← shiftedJacobiBilin_self (hShift 5) u (conformalField u a),
    shiftedJacobiBilin_conformalField (d := 5) (k := 5) hs hu.harmonic _ _ hZ] at hJ
  simp only [real_inner_self_eq_norm_sq] at hJ
  have h1 : hShift 5 - ((5 : ℕ) : ℝ) + 2 = 1 := by
    rw [hsh]
    norm_num
  rw [h1] at hJ
  push_cast at hJ
  norm_num at hJ ⊢
  exact hJ

end HarmonicMap
