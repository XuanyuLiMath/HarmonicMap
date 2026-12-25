module

public import HarmonicMap.SixSphere.LengthPairing

/-!
# II.B.5: the estimate (E.EM2) for the weighted mean of the even part

`main.tex` lines 3425–3445. With `φ = |V|` and `p' = p - ū`,
`14 |∫ φ p'|² / t ≤ 1.2 θ q_2 + 21 Var((φ - 1)²) U`.
-/

open MeasureTheory Metric
open scoped ContDiff RealInnerProductSpace

@[expose] public section

namespace HarmonicMap

/-- `ℝ^{n+1}`, the ambient space of `S^n`. -/
local notation "𝔼 " n:max => EuclideanSpace ℝ (Fin (n + 1))

variable {k : ℕ}

/-- If `h` is orthogonal to all polynomials of degree at most two then
`(∫ |V ξ| h)² ≤ (1/4) Var((|V ξ| - 1)²) ∫ h²`. -/
theorem QuadraticSplit.sq_integral_norm_mul_rest_le {y h : (𝔼 6) → ℝ} {β : ℝ}
    {T : (𝔼 6) →L[ℝ] 𝔼 6} (hs : QuadraticSplit y β T h) (V : (𝔼 6) →L[ℝ] 𝔼 k) :
    (∫ ξ, ‖V ξ‖ * h ξ ∂(sphereMeasure (𝔼 6))) ^ 2
      ≤ 1 / 4 * ((∫ ξ, ((‖V ξ‖ - 1) ^ 2) ^ 2 ∂(sphereMeasure (𝔼 6)))
          - (∫ ξ, (‖V ξ‖ - 1) ^ 2 ∂(sphereMeasure (𝔼 6))) ^ 2)
        * ∫ ξ, h ξ ^ 2 ∂(sphereMeasure (𝔼 6)) := by
  have cid : Continuous fun ξ : sphere (0 : 𝔼 6) 1 => (ξ : 𝔼 6) := continuous_subtype_val
  have cφ : Continuous fun ξ : sphere (0 : 𝔼 6) 1 => ‖V ξ‖ := (V.continuous.comp cid).norm
  have ch : Continuous fun ξ : sphere (0 : 𝔼 6) 1 => h ξ :=
    continuous_sphere_restrict hs.smooth.continuousOn
  have cw : Continuous fun ξ : sphere (0 : 𝔼 6) 1 => (‖V ξ‖ - 1) ^ 2 :=
    (cφ.sub continuous_const).pow 2
  obtain ⟨m, hm⟩ : ∃ m, m = ∫ ξ, (‖V ξ‖ - 1) ^ 2 ∂(sphereMeasure (𝔼 6)) := ⟨_, rfl⟩
  rw [← hm]
  -- `∫ |V ξ|² h = 0`
  have h1 : ∫ ξ, ‖V ξ‖ ^ 2 * h ξ ∂(sphereMeasure (𝔼 6)) = 0 := by
    have k1 : ∀ i : Fin 7, Integrable (fun ξ : sphere (0 : 𝔼 6) 1 =>
        ⟪(ξ : 𝔼 6), EuclideanSpace.basisFun (Fin 7) ℝ i⟫
          * ⟪(ξ : 𝔼 6), V.adjoint (V (EuclideanSpace.basisFun (Fin 7) ℝ i))⟫ * h ξ)
        (sphereMeasure (𝔼 6)) := fun i => integrable_sphere_of_continuous 6 _
      (((cid.inner continuous_const).mul (cid.inner continuous_const)).mul ch)
    calc ∫ ξ, ‖V ξ‖ ^ 2 * h ξ ∂(sphereMeasure (𝔼 6))
        = ∫ ξ, ∑ i : Fin 7, ⟪(ξ : 𝔼 6), EuclideanSpace.basisFun (Fin 7) ℝ i⟫
            * ⟪(ξ : 𝔼 6), V.adjoint (V (EuclideanSpace.basisFun (Fin 7) ℝ i))⟫ * h ξ
            ∂(sphereMeasure (𝔼 6)) := by
          refine integral_congr_ae (Filter.Eventually.of_forall fun ξ => ?_)
          change ‖V ξ‖ ^ 2 * h ξ = _
          have k2 := (EuclideanSpace.basisFun (Fin 7) ℝ).sum_inner_mul_inner (ξ : 𝔼 6)
            (V.adjoint (V ξ))
          rw [ContinuousLinearMap.adjoint_inner_right, real_inner_self_eq_norm_sq] at k2
          rw [← k2, Finset.sum_mul]
          refine Finset.sum_congr rfl fun i _ => ?_
          rw [ContinuousLinearMap.adjoint_inner_right, ContinuousLinearMap.adjoint_inner_right,
            real_inner_comm (V ξ)]
      _ = 0 := by
          rw [integral_finsetSum _ fun i _ => k1 i]
          exact Finset.sum_eq_zero fun i _ => hs.rest_two _ _
  have i1 : Integrable (fun ξ : sphere (0 : 𝔼 6) 1 => 1 / 2 * (‖V ξ‖ ^ 2 * h ξ))
      (sphereMeasure (𝔼 6)) :=
    integrable_sphere_of_continuous 6 _ (continuous_const.mul ((cφ.pow 2).mul ch))
  have i2 : Integrable (fun ξ : sphere (0 : 𝔼 6) 1 => 1 / 2 * (1 - m) * h ξ)
      (sphereMeasure (𝔼 6)) := integrable_sphere_of_continuous 6 _ (continuous_const.mul ch)
  have i3 : Integrable (fun ξ : sphere (0 : 𝔼 6) 1 => 1 / 2 * (m - (‖V ξ‖ - 1) ^ 2) * h ξ)
      (sphereMeasure (𝔼 6)) := integrable_sphere_of_continuous 6 _
    ((continuous_const.mul (continuous_const.sub cw)).mul ch)
  have i12 : Integrable (fun ξ : sphere (0 : 𝔼 6) 1 =>
      1 / 2 * (‖V ξ‖ ^ 2 * h ξ) + 1 / 2 * (1 - m) * h ξ) (sphereMeasure (𝔼 6)) := i1.add i2
  have h2 : ∫ ξ, ‖V ξ‖ * h ξ ∂(sphereMeasure (𝔼 6))
      = ∫ ξ, 1 / 2 * (m - (‖V ξ‖ - 1) ^ 2) * h ξ ∂(sphereMeasure (𝔼 6)) := by
    have k1 : ∫ ξ, ‖V ξ‖ * h ξ ∂(sphereMeasure (𝔼 6))
        = ∫ ξ, ((1 / 2 * (‖V ξ‖ ^ 2 * h ξ) + 1 / 2 * (1 - m) * h ξ)
            + 1 / 2 * (m - (‖V ξ‖ - 1) ^ 2) * h ξ) ∂(sphereMeasure (𝔼 6)) :=
      integral_congr_ae (Filter.Eventually.of_forall fun ξ => by ring)
    rw [k1, integral_add i12 i3, integral_add i1 i2, integral_const_mul, integral_const_mul, h1,
      hs.rest_zero, mul_zero, mul_zero, add_zero, zero_add]
  have i4 : Integrable (fun ξ : sphere (0 : 𝔼 6) 1 => (1 / 2 * (m - (‖V ξ‖ - 1) ^ 2)) ^ 2)
      (sphereMeasure (𝔼 6)) := integrable_sphere_of_continuous 6 _
    ((continuous_const.mul (continuous_const.sub cw)).pow 2)
  have h3 := sq_integral_le_of_sq_le (μ := sphereMeasure (𝔼 6)) i3 i4
    (integrable_sphere_of_continuous 6 _ (ch.pow 2)) (fun ξ => sq_nonneg _) (fun ξ => sq_nonneg _)
    (fun ξ => le_of_eq (mul_pow _ _ 2))
  have i5 : Integrable (fun ξ : sphere (0 : 𝔼 6) 1 => 1 / 4 * ((‖V ξ‖ - 1) ^ 2) ^ 2)
      (sphereMeasure (𝔼 6)) := integrable_sphere_of_continuous 6 _ (continuous_const.mul (cw.pow 2))
  have i6 : Integrable (fun ξ : sphere (0 : 𝔼 6) 1 => 1 / 2 * m * (‖V ξ‖ - 1) ^ 2)
      (sphereMeasure (𝔼 6)) := integrable_sphere_of_continuous 6 _ (continuous_const.mul cw)
  have i56 : Integrable (fun ξ : sphere (0 : 𝔼 6) 1 =>
      1 / 4 * ((‖V ξ‖ - 1) ^ 2) ^ 2 - 1 / 2 * m * (‖V ξ‖ - 1) ^ 2) (sphereMeasure (𝔼 6)) :=
    i5.sub i6
  have h4 : ∫ ξ, (1 / 2 * (m - (‖V ξ‖ - 1) ^ 2)) ^ 2 ∂(sphereMeasure (𝔼 6))
      = 1 / 4 * ((∫ ξ, ((‖V ξ‖ - 1) ^ 2) ^ 2 ∂(sphereMeasure (𝔼 6))) - m ^ 2) := by
    have k1 : ∫ ξ, (1 / 2 * (m - (‖V ξ‖ - 1) ^ 2)) ^ 2 ∂(sphereMeasure (𝔼 6))
        = ∫ ξ, ((1 / 4 * ((‖V ξ‖ - 1) ^ 2) ^ 2 - 1 / 2 * m * (‖V ξ‖ - 1) ^ 2) + 1 / 4 * m ^ 2)
            ∂(sphereMeasure (𝔼 6)) :=
      integral_congr_ae (Filter.Eventually.of_forall fun ξ => by ring)
    rw [k1, integral_add i56 (integrable_const _), integral_sub i5 i6, integral_const_mul,
      integral_const_mul, ← hm, integral_const, probReal_univ, one_smul]
    ring
  rw [h2]
  rw [h4] at h3
  exact h3

variable {u : (𝔼 6) → 𝔼 k} {e : OrthonormalBasis (Fin 7) ℝ (𝔼 6)} {x : Fin 7 → ℝ}

/-- Each coordinate of the even part has a splitting with mean `ū_α`. -/
theorem exists_quadraticSplit_evenPart (hu : IsSmoothLink 6 k u) (α : Fin (k + 1)) :
    ContDiffOn ℝ ∞ (homExt fun ξ => evenPart u ξ α) ({0}ᶜ : Set (𝔼 6)) ∧
      ∃ (T : (𝔼 6) →L[ℝ] 𝔼 6) (h : (𝔼 6) → ℝ),
        QuadraticSplit (fun ξ => evenPart u ξ α) (sphereAverage u α) T h := by
  have hp : ∀ (α : Fin (k + 1)) (w : 𝔼 k), (EuclideanSpace.proj α : 𝔼 k →L[ℝ] ℝ) w = w α :=
    fun _ _ => rfl
  have cu : Continuous fun ξ : sphere (0 : 𝔼 6) 1 => u ξ :=
    continuous_sphere_restrict hu.contDiffOn.continuousOn
  have hy : ContDiffOn ℝ ∞ (homExt fun ξ => evenPart u ξ α) ({0}ᶜ : Set (𝔼 6)) := by
    have k1 : (fun ξ => evenPart u ξ α) = fun ξ => 1 / 2 * (u ξ α + u (-ξ) α) := by
      funext ξ; simp [evenPart, mul_add]
    have k2 := contDiffOn_homExt_coord hu α
    have k3 := contDiffOn_homExt_comp_neg k2
    rw [k1]
    exact contDiffOn_const.mul (k2.add k3)
  have cE : Continuous fun ξ : sphere (0 : 𝔼 6) 1 => evenPart u ξ α :=
    continuous_sphere_restrict hy.continuousOn
  have cO : Continuous fun ξ : sphere (0 : 𝔼 6) 1 => oddPart u ξ α :=
    (EuclideanSpace.proj α : 𝔼 k →L[ℝ] ℝ).continuous.comp (continuous_oddPart_sphere hu)
  refine ⟨hy, exists_quadraticSplit hy (fun v => ?_) ?_⟩
  · refine sphere_integral_eq_zero_of_odd (d := 6) (f := fun ξ => ⟪ξ, v⟫ * evenPart u ξ α)
      fun ξ => ?_
    rw [evenPart_neg, inner_neg_left]
    ring
  · have k1 : ∫ ξ, u ξ α ∂(sphereMeasure (𝔼 6)) = sphereAverage u α :=
      (EuclideanSpace.proj (𝕜 := ℝ) α).integral_comp_comm (integrable_sphere_of_continuous 6 _ cu)
    have k2 : ∫ ξ, oddPart u ξ α ∂(sphereMeasure (𝔼 6)) = 0 :=
      sphere_integral_eq_zero_of_odd (d := 6) (f := fun ξ => oddPart u ξ α) fun ξ => by
        rw [oddPart_neg]; rfl
    have k3 : ∫ ξ, u ξ α ∂(sphereMeasure (𝔼 6))
        = ∫ ξ, (evenPart u ξ α + oddPart u ξ α) ∂(sphereMeasure (𝔼 6)) :=
      integral_congr_ae (Filter.Eventually.of_forall fun ξ => by
        change u ξ α = evenPart u ξ α + oddPart u ξ α
        rw [← hp α (u ξ), ← evenPart_add_oddPart (u := u) (ξ : 𝔼 6), map_add]
        rfl)
    rw [integral_add (integrable_sphere_of_continuous 6 _ cE)
      (integrable_sphere_of_continuous 6 _ cO), k2, add_zero, k1] at k3
    exact k3.symm

/-- For splittings of the coordinates of the even part, `n_2 = ∑_α ∫ ⟨ξ, T_α ξ⟩²` and
`θ n_2 = (2/9) ∑_α ∫ |V T_α ξ|²`. -/
theorem degreeMass_two_eq_quadratic (hu : IsSmoothLink 6 k u) (hs : 0 < firstHarmonicMass u)
    (ht : 6 < linkEnergy u) (x : Fin 7 → ℝ) {T : Fin (k + 1) → (𝔼 6) →L[ℝ] 𝔼 6}
    {h : Fin (k + 1) → (𝔼 6) → ℝ}
    (hT : ∀ α, QuadraticSplit (fun ξ => evenPart u ξ α) (sphereAverage u α) (T α) (h α)) :
    degreeMass u 2 = ∑ α, ∫ ξ, ⟪(ξ : 𝔼 6), T α ξ⟫ ^ 2 ∂(sphereMeasure (𝔼 6)) ∧
      (sixHarmonics u x).θ * degreeMass u 2
        = 2 / 9 * ∑ α, ∫ ξ, ‖normalizedHarmonic u (T α ξ)‖ ^ 2 ∂(sphereMeasure (𝔼 6)) := by
  have hc : ∀ α, componentClass 2 u α
      =ᵐ[sphereMeasure (𝔼 6)] fun ξ => (⟪(ξ : 𝔼 6), T α ξ⟫ : ℝ) := fun α => by
    have k1 := (hT α).harmonicProj_two (exists_quadraticSplit_evenPart hu α).1
    have k2 := harmonicProj_evenPart (contDiffOn_homExt_coord hu α) 2
    have k3 : (fun ξ : sphere (0 : 𝔼 6) 1 => evenPart u ξ α)
        = fun ξ : sphere (0 : 𝔼 6) 1 => 1 / 2 * (u ξ α + u (-ξ) α) := by
      funext ξ; simp [evenPart, mul_add]
    rw [ite_eq_left even_two] at k2
    rw [k3, k2] at k1
    exact k1
  refine ⟨?_, ?_⟩
  · rw [degreeMass_eq_sum_componentClass]
    refine Finset.sum_congr rfl fun α _ => ?_
    rw [← real_inner_self_eq_norm_sq, inner_eq_integral_of_aeeq _ _ (hc α) (hc α)]
    exact integral_congr_ae (Filter.Eventually.of_forall fun ξ => (sq _).symm)
  · have k1 : loweredTensor u 1 = ∑ α, 4 / 81
        * ∫ ξ, ‖normalizedHarmonic u (T α ξ)‖ ^ 2 ∂(sphereMeasure (𝔼 6)) := by
      rw [loweredTensor, Finset.sum_comm]
      refine Finset.sum_congr rfl fun α _ => ?_
      have k2 : ∀ β : Fin (k + 1),
          ‖tensorStep 1 (normalizedHarmonic u) (componentClass (1 + 1) u) β α‖ ^ 2
          = 4 / 567 * ‖ContinuousLinearMap.adjoint ((normalizedHarmonic u).comp (T α))
              (EuclideanSpace.basisFun (Fin (k + 1)) ℝ β)‖ ^ 2 := fun β => by
        refine ((hT α).normSq_dirStep_one (hc α) _).trans ?_
        congr 3
        refine ext_inner_right ℝ fun w => ?_
        rw [(hT α).symm, ContinuousLinearMap.adjoint_inner_left,
          ContinuousLinearMap.adjoint_inner_left, EuclideanSpace.basisFun_apply]
        rfl
      rw [Finset.sum_congr rfl fun β _ => k2 β, ← Finset.mul_sum,
        sum_normSq_adjoint_eq_sphere_integral]
      simp only [ContinuousLinearMap.comp_apply]
      push_cast
      ring
    have k3 := (degree_lowered u hs 1).1
    have k4 := (theta_mul u ht x).1
    rw [k1, ← Finset.mul_sum] at k3
    push_cast at k3
    linarith

/-- **(E.EM2)**, `main.tex` lines 3425–3445: with `φ = |V|` and `p' = p - ū`,
`14 |∫ φ p'|² / t ≤ 1.2 θ q_2 + 21 Var((φ - 1)²) U`. -/
theorem normSq_weightedEvenMean_le (hu : IsSmoothLink 6 k u) (hF : IsSingularFrame u e x)
    (hs : 0 < firstHarmonicMass u) (ht : 6 < linkEnergy u) :
    14 * ‖weightedEvenMean u‖ ^ 2 / (linkEnergy u - 6)
      ≤ 1.2 * (sixHarmonics u x).θ * (sixHarmonics u x).q 2
        + 21 * lengthVariance x 1 * (sixHarmonics u x).U := by
  have ht0 : 0 < linkEnergy u - 6 := by linarith
  choose T h hT using fun α => (exists_quadraticSplit_evenPart hu α).2
  have hθ := (degreeMass_two_eq_quadratic hu hs ht x hT)
  have cid : Continuous fun ξ : sphere (0 : 𝔼 6) 1 => (ξ : 𝔼 6) := continuous_subtype_val
  have cφ : Continuous fun ξ : sphere (0 : 𝔼 6) 1 => ‖normalizedHarmonic u ξ‖ :=
    ((normalizedHarmonic u).continuous.comp cid).norm
  have ch : ∀ α, Continuous fun ξ : sphere (0 : 𝔼 6) 1 => h α ξ := fun α =>
    continuous_sphere_restrict (hT α).smooth.continuousOn
  -- the quadratic part and the rest of one coordinate
  have hA : ∀ α, 64 * (∫ ξ, ‖normalizedHarmonic u ξ‖ * ⟪(ξ : 𝔼 6), T α ξ⟫
        ∂(sphereMeasure (𝔼 6))) ^ 2
      ≤ ∫ ξ, ‖normalizedHarmonic u (T α ξ)‖ ^ 2 ∂(sphereMeasure (𝔼 6)) := fun α =>
    sq_integral_norm_mul_quadratic_le (normalizedHarmonic u) (hT α).symm
      ((hT α).sum_inner_apply e)
  have hR : ∀ α, (∫ ξ, ‖normalizedHarmonic u ξ‖ * h α ξ ∂(sphereMeasure (𝔼 6))) ^ 2
      ≤ 1 / 4 * lengthVariance x 1 * ∫ ξ, h α ξ ^ 2 ∂(sphereMeasure (𝔼 6)) := fun α => by
    rw [(length_moments hF hs).2.2.2.1 1]
    exact (hT α).sq_integral_norm_mul_rest_le (normalizedHarmonic u)
  have hw : ∀ α, weightedEvenMean u α
      = (∫ ξ, ‖normalizedHarmonic u ξ‖ * ⟪(ξ : 𝔼 6), T α ξ⟫ ∂(sphereMeasure (𝔼 6)))
        + ∫ ξ, ‖normalizedHarmonic u ξ‖ * h α ξ ∂(sphereMeasure (𝔼 6)) := fun α => by
    have k1 : Integrable (fun ξ : sphere (0 : 𝔼 6) 1 =>
        ‖normalizedHarmonic u ξ‖ • (evenPart u ξ - sphereAverage u)) (sphereMeasure (𝔼 6)) :=
      integrable_sphere_of_continuous 6 _
        (cφ.smul ((continuous_evenPart_sphere hu).sub continuous_const))
    have k2 := (EuclideanSpace.proj (𝕜 := ℝ) α).integral_comp_comm k1
    have j1 : Integrable (fun ξ : sphere (0 : 𝔼 6) 1 =>
        ‖normalizedHarmonic u ξ‖ * ⟪(ξ : 𝔼 6), T α ξ⟫) (sphereMeasure (𝔼 6)) :=
      integrable_sphere_of_continuous 6 _ (cφ.mul (continuous_sphere_quadratic (T α)))
    have j2 : Integrable (fun ξ : sphere (0 : 𝔼 6) 1 => ‖normalizedHarmonic u ξ‖ * h α ξ)
        (sphereMeasure (𝔼 6)) := integrable_sphere_of_continuous 6 _ (cφ.mul (ch α))
    rw [← integral_add j1 j2]
    refine Eq.trans k2.symm (integral_congr_ae (Filter.Eventually.of_forall fun ξ => ?_))
    change ‖normalizedHarmonic u ξ‖ * (evenPart u ξ α - sphereAverage u α) = _
    have k3 : evenPart u ξ α = sphereAverage u α + ⟪(ξ : 𝔼 6), T α ξ⟫ + h α ξ := (hT α).eq ξ
    rw [k3]
    ring
  -- the masses of the rests add up to `t U`
  have hH : ∑ α, ∫ ξ, h α ξ ^ 2 ∂(sphereMeasure (𝔼 6))
      = (linkEnergy u - 6) * (sixHarmonics u x).U := by
    rw [(reducedScalar_relations hu x hs ht).2.1, hθ.1]
    have k1 : ∫ ξ, ‖evenPart u ξ‖ ^ 2 ∂(sphereMeasure (𝔼 6))
        = ∑ α, ∫ ξ, evenPart u ξ α ^ 2 ∂(sphereMeasure (𝔼 6)) := by
      have j1 : ∀ α, Integrable (fun ξ : sphere (0 : 𝔼 6) 1 => evenPart u ξ α ^ 2)
          (sphereMeasure (𝔼 6)) := fun α => integrable_sphere_of_continuous 6 _
        (((EuclideanSpace.proj α : 𝔼 k →L[ℝ] ℝ).continuous.comp
          (continuous_evenPart_sphere hu)).pow 2)
      rw [← integral_finsetSum _ fun α _ => j1 α]
      exact integral_congr_ae (Filter.Eventually.of_forall fun ξ =>
        EuclideanSpace.real_norm_sq_eq _)
    rw [k1, Finset.sum_congr rfl fun α _ => (hT α).integral_sq, Finset.sum_add_distrib,
      Finset.sum_add_distrib, ← EuclideanSpace.real_norm_sq_eq]
    ring
  -- the sum over the coordinates
  have hJ0 : 0 ≤ ∑ α, ∫ ξ, ‖normalizedHarmonic u (T α ξ)‖ ^ 2 ∂(sphereMeasure (𝔼 6)) :=
    Finset.sum_nonneg fun α _ => integral_nonneg fun ξ => sq_nonneg _
  have hsum : 14 * ‖weightedEvenMean u‖ ^ 2
      ≤ 14 * 1.2 / 64 * (∑ α, ∫ ξ, ‖normalizedHarmonic u (T α ξ)‖ ^ 2 ∂(sphereMeasure (𝔼 6)))
        + 21 * lengthVariance x 1 * ∑ α, ∫ ξ, h α ξ ^ 2 ∂(sphereMeasure (𝔼 6)) := by
    rw [EuclideanSpace.real_norm_sq_eq, Finset.mul_sum, Finset.mul_sum, Finset.mul_sum,
      ← Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun α _ => ?_
    rw [hw α]
    have k1 := hA α
    have k2 := hR α
    set a := ∫ ξ, ‖normalizedHarmonic u ξ‖ * ⟪(ξ : 𝔼 6), T α ξ⟫ ∂(sphereMeasure (𝔼 6))
    set b := ∫ ξ, ‖normalizedHarmonic u ξ‖ * h α ξ ∂(sphereMeasure (𝔼 6))
    have k3 : (a + b) ^ 2 ≤ 1.2 * a ^ 2 + 6 * b ^ 2 := by nlinarith [sq_nonneg (a - 5 * b)]
    linarith
  have hq : (sixHarmonics u x).q 2 = degreeMass u 2 / (linkEnergy u - 6) := by
    change (if (2 : ℕ) = 1 then (0 : ℝ) else _) = _
    exact ite_eq_right (by norm_num)
  rw [div_le_iff₀ ht0, hq]
  rw [hH] at hsum
  have k4 : (1.2 * (sixHarmonics u x).θ * (degreeMass u 2 / (linkEnergy u - 6))
        + 21 * lengthVariance x 1 * (sixHarmonics u x).U) * (linkEnergy u - 6)
      = 1.2 * ((sixHarmonics u x).θ * degreeMass u 2)
        + 21 * lengthVariance x 1 * ((linkEnergy u - 6) * (sixHarmonics u x).U) := by
    field_simp
  rw [k4, hθ.2]
  linarith

end HarmonicMap
