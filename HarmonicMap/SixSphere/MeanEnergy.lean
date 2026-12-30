module

public import HarmonicMap.Link.DegreeMass
public import HarmonicMap.Link.StressHessian
public import HarmonicMap.SixSphere.Projection

/-!
# II.1.1 and III.1.2: the mean of a stable link

`main.tex` lines 943–979. The first row of (E.2) bounds `|∇u|²` in each degree `i ≥ 2`, and `∫
|∇u|² u = 0` turns this into (E.4), `E B ≤ a_E (E - 6 + 6 B)` with `B = |ū|²` (`energy_mean_le`).
For `k = 6` the same argument gives (10) of Part III (`energy_mean_le_self`).

The paper tests the stress with the Hessians of all degrees. Here only the degrees two and three
are tested (`sq_harmonic_pairing_le`): from degree four on, the variance term of (E.2) alone gives
a larger weight than degree two (`weighted_pairing_nonneg`).
-/

open MeasureTheory Metric
open scoped ContDiff Laplacian RealInnerProductSpace

@[expose] public section

namespace HarmonicMap

/-- `ℝ^{n+1}`, the ambient space of `S^n`. -/
local notation "𝔼 " n:max => EuclideanSpace ℝ (Fin (n + 1))

variable {k : ℕ} {u : (𝔼 6) → 𝔼 k}

/-- The Hessian pairing for a combination of harmonic polynomials of degrees two and three: with
`N_i = ∫ P_i²` and `x_i = ∫ |∇u|² P_i`, tested on `a P₂ + b P₃`. -/
theorem sq_harmonic_pairing_le (hu : IsSmoothLink 6 k u)
    (hharm : IsHarmonicMapOn (homExt u) (sphere 0 1)) {P Q : MvPolynomial (Fin 7) ℝ}
    (hP : P.IsHomogeneous 2) (hP' : ∑ i, MvPolynomial.pderiv i (MvPolynomial.pderiv i P) = 0)
    (hQ : Q.IsHomogeneous 3) (hQ' : ∑ i, MvPolynomial.pderiv i (MvPolynomial.pderiv i Q) = 0)
    (a b : ℝ) :
    (14 * a * (∫ ξ, gradNormSq (homExt u) ξ * MvPolynomial.eval (fun i => (ξ : 𝔼 6) i) P
          ∂(sphereMeasure (𝔼 6)))
        + 24 * b * ∫ ξ, gradNormSq (homExt u) ξ * MvPolynomial.eval (fun i => (ξ : 𝔼 6) i) Q
          ∂(sphereMeasure (𝔼 6))) ^ 2
      ≤ 15 / 2 * stressMass u
        * (112 * a ^ 2 * (∫ ξ, MvPolynomial.eval (fun i => (ξ : 𝔼 6) i) P ^ 2
            ∂(sphereMeasure (𝔼 6)))
          + 432 * b ^ 2 * ∫ ξ, MvPolynomial.eval (fun i => (ξ : 𝔼 6) i) Q ^ 2
            ∂(sphereMeasure (𝔼 6))) := by
  set p : (𝔼 6) → ℝ := fun x => MvPolynomial.eval (fun i => x i) P with hp
  set q : (𝔼 6) → ℝ := fun x => MvPolynomial.eval (fun i => x i) Q with hq
  have hps : ContDiffOn ℝ ∞ (homExt p) {0}ᶜ := contDiffOn_homExt_evalPoly 6 P
  have hqs : ContDiffOn ℝ ∞ (homExt q) {0}ᶜ := contDiffOn_homExt_evalPoly 6 Q
  have hψ : ContDiffOn ℝ ∞ (homExt fun x => a * p x + b * q x) {0}ᶜ :=
    (contDiffOn_const.mul hps).add (contDiffOn_const.mul hqs)
  have hpc : Continuous fun ξ : sphere (0 : 𝔼 6) 1 => p ξ :=
    continuous_sphere_restrict hps.continuousOn
  have hqc : Continuous fun ξ : sphere (0 : 𝔼 6) 1 => q ξ :=
    continuous_sphere_restrict hqs.continuousOn
  have hec : Continuous fun ξ : sphere (0 : 𝔼 6) 1 => gradNormSq (homExt u) ξ :=
    continuous_sphere_of_continuousOn (continuousOn_gradNormSq (d := 6) hu.contDiffOn)
  -- eigenvalues `14` and `24`
  have hΔ : ∀ ξ : sphere (0 : 𝔼 6) 1, Δ (homExt fun x => a * p x + b * q x) (ξ : 𝔼 6)
      = -(14 * a * p ξ + 24 * b * q ξ) := by
    intro ξ
    have hξ0 : (ξ : 𝔼 6) ≠ 0 := ne_of_mem_sphere ξ.2 one_ne_zero
    have ho : ({0}ᶜ : Set (𝔼 6)) ∈ nhds (ξ : 𝔼 6) := isOpen_compl_singleton.mem_nhds hξ0
    have h1 := laplacian_homExt_harmonicPoly 6 2 P hP hP' ξ ξ.2
    have h2 := laplacian_homExt_harmonicPoly 6 3 Q hQ hQ' ξ ξ.2
    have e1 : (homExt fun x => a * p x + b * q x) = (a • homExt p) + (b • homExt q) := by
      funext x; simp [homExt]
    have hp2 : ContDiffAt ℝ 2 (homExt p) (ξ : 𝔼 6) := (hps.contDiffAt ho).of_le (by norm_cast)
    have hq2 : ContDiffAt ℝ 2 (homExt q) (ξ : 𝔼 6) := (hqs.contDiffAt ho).of_le (by norm_cast)
    have ha2 : ContDiffAt ℝ 2 (a • homExt p) (ξ : 𝔼 6) := hp2.const_smul a
    have hb2 : ContDiffAt ℝ 2 (b • homExt q) (ξ : 𝔼 6) := hq2.const_smul b
    rw [e1, ha2.laplacian_add hb2,
      InnerProductSpace.laplacian_smul a hp2, InnerProductSpace.laplacian_smul b hq2, h1, h2]
    simp only [sphericalEigenvalue, smul_eq_mul, hp, hq]
    push_cast; ring
  have i1 : Integrable (fun ξ : sphere (0 : 𝔼 6) 1 => gradNormSq (homExt u) ξ * p ξ)
      (sphereMeasure (𝔼 6)) := integrable_sphere_of_continuous 6 _ (hec.mul hpc)
  have i2 : Integrable (fun ξ : sphere (0 : 𝔼 6) 1 => gradNormSq (homExt u) ξ * q ξ)
      (sphereMeasure (𝔼 6)) := integrable_sphere_of_continuous 6 _ (hec.mul hqc)
  have i3 : Integrable (fun ξ : sphere (0 : 𝔼 6) 1 => p ξ ^ 2) (sphereMeasure (𝔼 6)) :=
    integrable_sphere_of_continuous 6 _ (hpc.pow 2)
  have i4 : Integrable (fun ξ : sphere (0 : 𝔼 6) 1 => q ξ ^ 2) (sphereMeasure (𝔼 6)) :=
    integrable_sphere_of_continuous 6 _ (hqc.pow 2)
  have i5 : Integrable (fun ξ : sphere (0 : 𝔼 6) 1 => p ξ * q ξ) (sphereMeasure (𝔼 6)) :=
    integrable_sphere_of_continuous 6 _ (hpc.mul hqc)
  have horth : ∫ ξ, p ξ * q ξ ∂(sphereMeasure (𝔼 6)) = 0 :=
    harmonicPoly_integral_orthogonal 6 (by norm_num) P Q hP hP' hQ hQ'
  have h := sq_integral_energy_laplacian_le hu hharm hψ
  have hG : ∫ ξ, gradNormSq (homExt fun x => a * p x + b * q x) ξ ∂(sphereMeasure (𝔼 6))
      = -∫ ξ, Δ (homExt fun x => a * p x + b * q x) ξ * (a * p ξ + b * q ξ)
        ∂(sphereMeasure (𝔼 6)) := by
    have h1 := sphere_green_identity 6 _ _ hψ hψ
    simp only [gradInner_self] at h1
    rw [h1]
    congr 1
    refine integral_congr_ae (Filter.Eventually.of_forall fun ξ => ?_)
    simp only [Real.inner_apply]
  rw [hG] at h
  simp only [hΔ] at h
  have c1 : ∫ ξ, gradNormSq (homExt u) ξ * -(14 * a * p ξ + 24 * b * q ξ) ∂(sphereMeasure (𝔼 6))
      = -(14 * a * (∫ ξ, gradNormSq (homExt u) ξ * p ξ ∂(sphereMeasure (𝔼 6)))
        + 24 * b * ∫ ξ, gradNormSq (homExt u) ξ * q ξ ∂(sphereMeasure (𝔼 6))) := by
    rw [← integral_const_mul, ← integral_const_mul,
      ← integral_add (i1.const_mul _) (i2.const_mul _), ← integral_neg]
    exact integral_congr_ae (Filter.Eventually.of_forall fun ξ => by simp only []; ring)
  have c2 : ∀ x y z : ℝ, ∫ ξ, (x * p ξ ^ 2 + y * (p ξ * q ξ) + z * q ξ ^ 2) ∂(sphereMeasure (𝔼 6))
      = x * (∫ ξ, p ξ ^ 2 ∂(sphereMeasure (𝔼 6))) + z * ∫ ξ, q ξ ^ 2 ∂(sphereMeasure (𝔼 6)) := by
    intro x y z
    have j1 : Integrable (fun ξ : sphere (0 : 𝔼 6) 1 => x * p ξ ^ 2 + y * (p ξ * q ξ))
        (sphereMeasure (𝔼 6)) := (i3.const_mul x).add (i5.const_mul y)
    rw [integral_add j1 (i4.const_mul z),
      integral_add (i3.const_mul x) (i5.const_mul y), integral_const_mul, integral_const_mul,
      integral_const_mul, horth]
    ring
  have c3 : ∫ ξ, (-(14 * a * p ξ + 24 * b * q ξ)) ^ 2 ∂(sphereMeasure (𝔼 6))
      = 196 * a ^ 2 * (∫ ξ, p ξ ^ 2 ∂(sphereMeasure (𝔼 6)))
        + 576 * b ^ 2 * ∫ ξ, q ξ ^ 2 ∂(sphereMeasure (𝔼 6)) := by
    rw [← c2 (196 * a ^ 2) (672 * a * b)]
    exact integral_congr_ae (Filter.Eventually.of_forall fun ξ => by simp only []; ring)
  have c4 : ∫ ξ, -(14 * a * p ξ + 24 * b * q ξ) * (a * p ξ + b * q ξ) ∂(sphereMeasure (𝔼 6))
      = -(14 * a ^ 2) * (∫ ξ, p ξ ^ 2 ∂(sphereMeasure (𝔼 6)))
        + -(24 * b ^ 2) * ∫ ξ, q ξ ^ 2 ∂(sphereMeasure (𝔼 6)) := by
    rw [← c2 (-(14 * a ^ 2)) (-(38 * a * b))]
    exact integral_congr_ae (Filter.Eventually.of_forall fun ξ => by simp only []; ring)
  rw [c1, c3, c4, neg_sq] at h
  refine h.trans (le_of_eq ?_)
  ring

/-- **(E.3), first part**: `∫ |∇u|² ξ = 0`. The trace-free Hessian of a linear function vanishes. -/
theorem integral_gradNormSq_mul_inner_eq_zero (hu : IsSmoothLink 6 k u)
    (hharm : IsHarmonicMapOn (homExt u) (sphere 0 1)) (a : 𝔼 6) :
    ∫ ξ, gradNormSq (homExt u) ξ * ⟪(ξ : 𝔼 6), a⟫ ∂(sphereMeasure (𝔼 6)) = 0 := by
  have hψ : ContDiffOn ℝ ∞ (homExt fun x => innerSL ℝ a x) ({0}ᶜ : Set (𝔼 6)) :=
    contDiffOn_homExt_of_contDiffOn (innerSL ℝ a).contDiff.contDiffOn
  have hΔ : ∀ ξ : sphere (0 : 𝔼 6) 1, Δ (homExt fun x => innerSL ℝ a x) (ξ : 𝔼 6)
      = -6 * innerSL ℝ a (ξ : 𝔼 6) := fun ξ => by
    rw [laplacian_homExt_linear (innerSL ℝ a) ξ ξ.2, finrank_euclideanSpace_fin, smul_eq_mul]
    norm_num
  have h := sq_integral_energy_laplacian_le hu hharm hψ
  have hG := sphere_green_identity 6 _ _ hψ hψ
  simp only [gradInner_self] at hG
  rw [hG] at h
  simp only [hΔ, Real.inner_apply] at h
  have c1 : ∫ ξ, gradNormSq (homExt u) ξ * (-6 * innerSL ℝ a (ξ : 𝔼 6)) ∂(sphereMeasure (𝔼 6))
      = -6 * ∫ ξ, gradNormSq (homExt u) ξ * ⟪(ξ : 𝔼 6), a⟫ ∂(sphereMeasure (𝔼 6)) := by
    rw [← integral_const_mul]
    refine integral_congr_ae (Filter.Eventually.of_forall fun ξ => ?_)
    simp only [innerSL_apply_apply, real_inner_comm a]; ring
  have c2 : ∫ ξ, (-6 * innerSL ℝ a (ξ : 𝔼 6)) ^ 2 ∂(sphereMeasure (𝔼 6))
      = 36 * ∫ ξ, innerSL ℝ a (ξ : 𝔼 6) ^ 2 ∂(sphereMeasure (𝔼 6)) := by
    rw [← integral_const_mul]
    exact integral_congr_ae (Filter.Eventually.of_forall fun ξ => by simp only []; ring)
  have c3 : ∫ ξ, -6 * innerSL ℝ a (ξ : 𝔼 6) * innerSL ℝ a (ξ : 𝔼 6) ∂(sphereMeasure (𝔼 6))
      = -6 * ∫ ξ, innerSL ℝ a (ξ : 𝔼 6) ^ 2 ∂(sphereMeasure (𝔼 6)) := by
    rw [← integral_const_mul]
    exact integral_congr_ae (Filter.Eventually.of_forall fun ξ => by simp only []; ring)
  rw [c1, c2, c3] at h
  have h0 : (-6 * ∫ ξ, gradNormSq (homExt u) ξ * ⟪(ξ : 𝔼 6), a⟫ ∂(sphereMeasure (𝔼 6))) ^ 2 ≤ 0 :=
    h.trans (le_of_eq (by ring))
  have h1 := pow_eq_zero_iff two_ne_zero |>.mp (le_antisymm h0 (sq_nonneg _))
  linarith

/-- `|∇u|²` is smooth on the sphere. -/
theorem contDiffOn_homExt_gradNormSq (hu : IsSmoothLink 6 k u) :
    ContDiffOn ℝ ∞ (homExt (gradNormSq (homExt u))) {0}ᶜ :=
  contDiffOn_homExt_of_contDiffOn (contDiffOn_gradNormSq hu.contDiffOn isOpen_compl_singleton)

/-- The degrees two and three of `|∇u|²` are controlled by the stress (`main.tex` lines 951–957). -/
theorem harmonic_energy_le_stressMass (hu : IsSmoothLink 6 k u)
    (hharm : IsHarmonicMapOn (homExt u) (sphere 0 1)) :
    7 / 30 * harmonicComponentSq 6 2 (gradNormSq (homExt u))
      + 8 / 45 * harmonicComponentSq 6 3 (gradNormSq (homExt u)) ≤ stressMass u := by
  have hm : MemLp (fun ξ : sphere (0 : 𝔼 6) 1 => gradNormSq (homExt u) ξ) 2
      (sphereMeasure (𝔼 6)) :=
    memLp_sphere_of_continuousOn_homExt 6 _ (contDiffOn_homExt_gradNormSq hu).continuousOn
  have hZ : 0 ≤ stressMass u := integral_nonneg fun ξ => stressNormSq_nonneg hu ξ.2
  have key : ∀ j, ∃ P : MvPolynomial (Fin 7) ℝ, P.IsHomogeneous j ∧
      ∑ i, MvPolynomial.pderiv i (MvPolynomial.pderiv i P) = 0 ∧
      ∫ ξ, gradNormSq (homExt u) ξ * MvPolynomial.eval (fun i => (ξ : 𝔼 6) i) P
        ∂(sphereMeasure (𝔼 6)) = harmonicComponentSq 6 j (gradNormSq (homExt u)) ∧
      ∫ ξ, MvPolynomial.eval (fun i => (ξ : 𝔼 6) i) P ^ 2 ∂(sphereMeasure (𝔼 6))
        = harmonicComponentSq 6 j (gradNormSq (homExt u)) := by
    intro j
    have hφ := harmonicProj_mem 6 j (fun ξ : sphere (0 : 𝔼 6) 1 => gradNormSq (homExt u) ξ)
    obtain ⟨P, hP, hP', hPφ⟩ := exists_harmonicPoly_of_mem hφ
    refine ⟨P, hP, hP', ?_, ?_⟩
    · rw [harmonicComponentSq_eq_normSq, ← real_inner_self_eq_norm_sq,
        inner_harmonicProj_eq_integral hφ hPφ hm]
      exact integral_congr_ae (Filter.Eventually.of_forall fun ξ => mul_comm _ _)
    · rw [harmonicComponentSq_eq_normSq, ← real_inner_self_eq_norm_sq,
        inner_eq_integral_of_aeeq _ _ hPφ hPφ]
      exact integral_congr_ae (Filter.Eventually.of_forall fun ξ => pow_two _)
  obtain ⟨P, hP, hP', p1, p2⟩ := key 2
  obtain ⟨Q, hQ, hQ', q1, q2⟩ := key 3
  have h := sq_harmonic_pairing_le hu hharm hP hP' hQ hQ' (1 / 8) (1 / 18)
  rw [p1, p2, q1, q2] at h
  have h2 := harmonicComponentSq_nonneg 6 2 (gradNormSq (homExt u))
  have h3 := harmonicComponentSq_nonneg 6 3 (gradNormSq (homExt u))
  set c2 := harmonicComponentSq 6 2 (gradNormSq (homExt u))
  set c3 := harmonicComponentSq 6 3 (gradNormSq (homExt u))
  by_contra hlt
  rw [not_le] at hlt
  have hY : 0 < 7 / 4 * c2 + 4 / 3 * c3 := by nlinarith
  have h4 : (7 / 4 * c2 + 4 / 3 * c3) * (7 / 4 * c2 + 4 / 3 * c3)
      ≤ (15 / 2 * stressMass u) * (7 / 4 * c2 + 4 / 3 * c3) := by nlinarith
  have h5 := le_of_mul_le_mul_right h4 hY
  linarith

/-- The first row of the strain inequality for `V = ∫ |∇u|⁴ - E²` and `Z`. -/
theorem energy_variance_le (hk : 6 ≤ k) (hu : IsStableLink 6 k u) :
    (21 + 11 * ((k : ℝ) - 6)) / 81 * (energySq u - linkEnergy u ^ 2)
        + (180 + 30 * ((k : ℝ) - 6)) / 81 * stressMass u
      ≤ (355 / 72 + 25 / 27 * ((k : ℝ) - 6)) * linkEnergy u
        - (21 + 11 * ((k : ℝ) - 6)) / 81 * linkEnergy u ^ 2 := by
  have h := (strain_inequality hk hu).1
  have hU : 0 ≤ stressRatio u := integral_nonneg fun ξ =>
    div_nonneg (stressNormSq_nonneg hu.toIsSmoothLink ξ.2) (gradNormSq_nonneg _ _)
  linarith

/-- One degree of the weighted Cauchy inequality. -/
theorem weighted_pair_nonneg {𝓗 : Type*} [NormedAddCommGroup 𝓗] [InnerProductSpace ℝ 𝓗] (x y : 𝓗)
    {a c w : ℝ} (ha : 0 < a) (hw : 0 < w) (h : w ≤ a * c) (s : ℝ) :
    0 ≤ s ^ 2 * (a * ‖x‖ ^ 2) + 2 * s * ⟪x, y⟫ + c / w * ‖y‖ ^ 2 := by
  have h1 := sq_nonneg ‖(s * a) • x + y‖
  rw [← real_inner_self_eq_norm_sq, inner_add_left, inner_add_right, inner_add_right,
    real_inner_smul_left, real_inner_smul_left, real_inner_smul_right, real_inner_smul_right,
    real_inner_comm x y, real_inner_self_eq_norm_sq, real_inner_self_eq_norm_sq] at h1
  have h2 : 1 / a ≤ c / w := by rw [div_le_div_iff₀ ha hw]; linarith
  have h3 := mul_le_mul_of_nonneg_right h2 (sq_nonneg ‖y‖)
  have h4 : 0 ≤ 1 / a * (s ^ 2 * a ^ 2 * ‖x‖ ^ 2 + 2 * s * a * ⟪x, y⟫ + ‖y‖ ^ 2) :=
    mul_nonneg (by positivity) (by linarith)
  have h5 : 1 / a * (s ^ 2 * a ^ 2 * ‖x‖ ^ 2 + 2 * s * a * ⟪x, y⟫ + ‖y‖ ^ 2)
      = s ^ 2 * (a * ‖x‖ ^ 2) + 2 * s * ⟪x, y⟫ + 1 / a * ‖y‖ ^ 2 := by field_simp
  linarith

/-- The weighted pairing of `|∇u|²` with a function `φ` that satisfies `∫ |∇u|² φ = 0`, for every
real `s` (`main.tex` lines 965–970). -/
theorem weighted_pairing_nonneg (hu : IsSmoothLink 6 k u)
    (hharm : IsHarmonicMapOn (homExt u) (sphere 0 1)) {φ : (𝔼 6) → ℝ}
    (hφ : ContDiffOn ℝ ∞ (homExt φ) {0}ᶜ)
    (h0 : ∫ ξ, gradNormSq (homExt u) ξ * φ ξ ∂(sphereMeasure (𝔼 6)) = 0) {j : ℝ} (hj : 0 ≤ j)
    (s : ℝ) :
    0 ≤ s ^ 2 * ((21 + 11 * j) / 81 * (energySq u - linkEnergy u ^ 2)
          + (180 + 30 * j) / 81 * stressMass u)
        - 2 * s * (linkEnergy u * ∫ ξ, φ ξ ∂(sphereMeasure (𝔼 6)))
        + 1 / ((504 + 144 * j) / 81) * ((∫ ξ, gradNormSq (homExt φ) ξ ∂(sphereMeasure (𝔼 6)))
          - 6 * ((∫ ξ, φ ξ ^ 2 ∂(sphereMeasure (𝔼 6)))
            - (∫ ξ, φ ξ ∂(sphereMeasure (𝔼 6))) ^ 2)) := by
  set e := gradNormSq (homExt u) with he
  have hes : ContDiffOn ℝ ∞ (homExt e) {0}ᶜ := contDiffOn_homExt_gradNormSq hu
  obtain ⟨a1, -⟩ := hasSum_degree_tail (d := 6) hes
  obtain ⟨b1, b2⟩ := hasSum_degree_tail (d := 6) hφ
  have hx := hasSum_inner_harmonicProj hes hφ
  rw [h0] at hx
  have hx' := (hasSum_nat_add_iff' 2).mpr hx
  -- degrees zero and one
  have e1 : harmonicComponentSq 6 1 e = 0 := by
    refine harmonicComponentSq_one_eq_zero 6 e hes fun a => ?_
    rw [← integral_gradNormSq_mul_inner_eq_zero hu hharm a]
    exact integral_congr_ae (Filter.Eventually.of_forall fun ξ => mul_comm _ _)
  have e0 : harmonicComponentSq 6 0 e = linkEnergy u ^ 2 := harmonicComponentSq_zero hes
  have f0 := harmonicComponentSq_zero (d := 6) hφ
  have x1 : harmonicProj 6 1 (fun ξ : sphere (0 : 𝔼 6) 1 => e ξ) = 0 := by
    have h := harmonicComponentSq_eq_normSq 6 1 e
    rw [e1] at h
    exact norm_eq_zero.mp (pow_eq_zero_iff two_ne_zero |>.mp h.symm)
  have x0 : ⟪harmonicProj 6 0 (fun ξ : sphere (0 : 𝔼 6) 1 => e ξ),
      harmonicProj 6 0 (fun ξ : sphere (0 : 𝔼 6) 1 => φ ξ)⟫
      = linkEnergy u * ∫ ξ, φ ξ ∂(sphereMeasure (𝔼 6)) := by
    obtain ⟨v, v1, v2⟩ := exists_harmonicProj_zero 6
    rw [v2 e hes, v2 φ hφ, real_inner_smul_left, real_inner_smul_right, v1, mul_one]
    rfl
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add, x0, x1, inner_zero_left]
    at hx'
  rw [e0, e1] at a1
  rw [f0] at b1
  have hZ := harmonic_energy_le_stressMass hu hharm
  -- the extra weight in degrees two and three
  have hz := (hasSum_ite_eq (0 : ℕ) (7 / 30 * harmonicComponentSq 6 2 e)).add
    (hasSum_ite_eq (1 : ℕ) (8 / 45 * harmonicComponentSq 6 3 e))
  set w := (504 + 144 * j) / 81 with hw
  have hw0 : 0 < w := by positivity
  have hS := (((a1.mul_left (s ^ 2 * ((21 + 11 * j) / 81))).add
    (hz.mul_left (s ^ 2 * ((180 + 30 * j) / 81)))).add (hx'.mul_left (2 * s))).add
      ((b2.sub (b1.mul_left 6)).mul_left (1 / w))
  have hn := hS.nonneg fun i => ?_
  · have hes2 : ∫ ξ, e ξ ^ 2 ∂(sphereMeasure (𝔼 6)) = energySq u := rfl
    rw [hes2] at hn
    have h2 := mul_le_mul_of_nonneg_left hZ (by positivity : 0 ≤ s ^ 2 * ((180 + 30 * j) / 81))
    push_cast at hn
    linarith
  · have hc := harmonicComponentSq_eq_normSq 6 (i + 2) e
    have hd := harmonicComponentSq_eq_normSq 6 (i + 2) φ
    set x := harmonicProj 6 (i + 2) (fun ξ : sphere (0 : 𝔼 6) 1 => e ξ)
    set y := harmonicProj 6 (i + 2) (fun ξ : sphere (0 : 𝔼 6) 1 => φ ξ)
    have term : ∀ θ z c : ℝ, 0 ≤ θ → z = θ * ‖x‖ ^ 2 → w ≤ ((21 + 11 * j) / 81
        + (180 + 30 * j) / 81 * θ) * c → 0 ≤ s ^ 2 * ((21 + 11 * j) / 81) * ‖x‖ ^ 2
          + s ^ 2 * ((180 + 30 * j) / 81) * z + 2 * s * ⟪x, y⟫
          + 1 / w * ((c + 6) * ‖y‖ ^ 2 - 6 * ‖y‖ ^ 2) := by
      intro θ z c hθ hz hc
      have h := weighted_pair_nonneg x y (by positivity) hw0 hc s
      rw [hz]
      refine h.trans (le_of_eq ?_)
      ring
    have hev : sphericalEigenvalue 6 (i + 2) = ((i + 2 : ℝ) * (i + 7) - 6) + 6 := by
      simp only [sphericalEigenvalue]; push_cast; ring
    simp only [hc, hd, hev]
    rcases i with _ | _ | i
    · refine term (7 / 30) _ _ (by norm_num) ?_ ?_
      · simp only [ite_true, zero_ne_one, ite_false, add_zero, ← hc]
      · rw [hw]; push_cast; linarith
    · refine term (8 / 45) _ _ (by norm_num) ?_ ?_
      · simp only [zero_add, one_ne_zero, ite_true, ite_false, ← hc]
      · rw [hw]; push_cast; linarith
    · refine term 0 _ _ le_rfl ?_ ?_
      · rw [ite_eq_right (by omega), ite_eq_right (by omega)]; ring
      · rw [hw]; push_cast
        have hi : (0 : ℝ) ≤ i := Nat.cast_nonneg i
        nlinarith [mul_nonneg hi hj, mul_nonneg (mul_nonneg hi hi) hj, mul_nonneg hi hi]

-- The weighted pairing only requires `j = k - 6 ≥ 0`, including the self-map case.
private theorem energy_mean_le_of_six_le (hk : 6 ≤ k) (hu : IsStableLink 6 k u) :
    linkEnergy u * ‖sphereAverage u‖ ^ 2 * ((504 + 144 * ((k : ℝ) - 6)) / 81)
      ≤ (355 / 72 + 25 / 27 * ((k : ℝ) - 6) - (21 + 11 * ((k : ℝ) - 6)) / 81 * linkEnergy u)
        * (linkEnergy u - 6 * (1 - ‖sphereAverage u‖ ^ 2)) := by
  have hs := hu.toIsSmoothLink
  have hh := hu.harmonic
  have hj : (0 : ℝ) ≤ (k : ℝ) - 6 := sub_nonneg.mpr (by exact_mod_cast hk)
  have hφ : ContDiffOn ℝ ∞ (homExt fun ξ => (⟪u ξ, sphereAverage u⟫ : ℝ)) ({0}ᶜ : Set (𝔼 6)) :=
    ContDiffOn.inner ℝ hs.contDiffOn contDiffOn_const
  have huc : Continuous fun ξ : sphere (0 : 𝔼 6) 1 => u ξ :=
    continuous_sphere_restrict hs.contDiffOn.continuousOn
  have hE0 : 0 ≤ linkEnergy u := integral_nonneg fun ξ => gradNormSq_nonneg _ _
  -- harmonicity: `∫ |∇u|² u = 0`
  have h0 : ∫ ξ, gradNormSq (homExt u) ξ * ⟪u ξ, sphereAverage u⟫ ∂(sphereMeasure (𝔼 6)) = 0 := by
    rw [← integral_gradInner_link (d := 6) hs hh (g := fun _ => sphereAverage u) contDiffOn_const]
    have h : ∀ ξ : sphere (0 : 𝔼 6) 1,
        gradInner (homExt u) (homExt fun _ => sphereAverage u) (ξ : 𝔼 6) = 0 := fun ξ => by
      have hc : (homExt fun _ : 𝔼 6 => sphereAverage u) = fun _ => sphereAverage u := rfl
      simp [gradInner, hc]
    simp only [h, integral_zero]
  have hm : ∫ ξ, (⟪u ξ, sphereAverage u⟫ : ℝ) ∂(sphereMeasure (𝔼 6)) = ‖sphereAverage u‖ ^ 2 := by
    have h := sphereAverage_inner hs.contDiffOn (sphereAverage u)
    rw [real_inner_self_eq_norm_sq] at h
    rw [← h]
    exact integral_congr_ae (Filter.Eventually.of_forall fun ξ => real_inner_comm _ _)
  have h1 := weighted_pairing_nonneg hs hh hφ h0 hj
  obtain ⟨h2, h3⟩ := integral_component_eq (d := 6) hs hh (sphereAverage u)
  obtain ⟨h4, h5⟩ := residual_le_total hs hh (sphereAverage u)
  have hY := energy_variance_le hk hu
  have hV : 0 ≤ energySq u - linkEnergy u ^ 2 := sub_nonneg.mpr (sq_linkEnergy_le hs.contDiffOn)
  have hZ : 0 ≤ stressMass u := integral_nonneg fun ξ => stressNormSq_nonneg hs ξ.2
  rw [real_inner_self_eq_norm_sq] at h2
  simp only [hm, h2, h3] at h1
  have hE : ∫ ξ, gradNormSq (homExt u) ξ ∂(sphereMeasure (𝔼 6)) = linkEnergy u := rfl
  rw [hE] at h5
  set E := linkEnergy u
  set B := ‖sphereAverage u‖ ^ 2 with hB
  set K := 355 / 72 + 25 / 27 * ((k : ℝ) - 6)
  set P := (21 + 11 * ((k : ℝ) - 6)) / 81 with hP
  set w := (504 + 144 * ((k : ℝ) - 6)) / 81 with hw
  have hw0 : 0 < w := by positivity
  have hB0 : 0 ≤ B := sq_nonneg _
  have hP0 : 0 ≤ P := by positivity
  set T := E - 6 * (1 - B) with hT
  have hYE : 0 ≤ E * (K - P * E) := by
    have h6 : 0 ≤ (180 + 30 * ((k : ℝ) - 6)) / 81 * stressMass u := by positivity
    have h7 := mul_nonneg hP0 hV
    linarith
  -- the quadratic in `s`
  have h6 : ∀ s : ℝ, 0 ≤ E * (K - P * E) * (s * s) + -(2 * (E * B)) * s + B * T / w := by
    intro s
    have h7 := h1 s
    have h8 := mul_le_mul_of_nonneg_left hY (sq_nonneg s)
    have h9 := mul_le_mul_of_nonneg_left h5 (one_div_nonneg.mpr hw0.le)
    have h10 : B * T / w = 1 / w * (B * T) := by ring
    rw [h10]
    push_cast at h7
    linarith
  have h7 := discrim_le_zero h6
  have h8 : (E * B) ^ 2 * w ≤ E * (K - P * E) * (B * T) := by
    rw [discrim] at h7
    have h9 : 4 * (E * (K - P * E)) * (B * T / w) = 4 * (E * (K - P * E) * (B * T)) / w := by ring
    rw [h9, sub_nonpos, le_div_iff₀ hw0] at h7
    linarith
  have hT0 : 0 ≤ T := by
    obtain ⟨h9, h10⟩ := residual_le_total hs hh (EuclideanSpace.single 0 1)
    rw [hE] at h10
    have h11 : ‖(EuclideanSpace.single 0 1 : 𝔼 k)‖ = 1 := by simp
    rw [h11] at h10
    linarith
  rcases hE0.eq_or_lt with hE1 | hE1
  · rw [← hE1, zero_mul, zero_mul, mul_zero, sub_zero]
    exact mul_nonneg (by positivity) hT0
  · have hKP : 0 ≤ K - P * E := nonneg_of_mul_nonneg_right hYE hE1
    rcases hB0.eq_or_lt with hB1 | hB1
    · rw [← hB1, mul_zero, zero_mul]
      exact mul_nonneg hKP hT0
    · refine le_of_mul_le_mul_left ?_ (mul_pos hE1 hB1)
      linarith

/-- **(E.4), second inequality**, with the denominator of `a_E` cleared (`main.tex` lines 958–972).
For `j = k - 6` it is `E B ≤ a_E (E - 6 + 6 B)`. -/
theorem energy_mean_le (hk : 7 ≤ k) (hu : IsStableLink 6 k u) :
    linkEnergy u * ‖sphereAverage u‖ ^ 2 * ((504 + 144 * ((k : ℝ) - 6)) / 81)
      ≤ (355 / 72 + 25 / 27 * ((k : ℝ) - 6) - (21 + 11 * ((k : ℝ) - 6)) / 81 * linkEnergy u)
        * (linkEnergy u - 6 * (1 - ‖sphereAverage u‖ ^ 2)) :=
  energy_mean_le_of_six_le (by omega) hu

/-- **(10) of III.1.2.** The mean bound for self-maps of the six-sphere. -/
theorem energy_mean_le_self
    {u : EuclideanSpace ℝ (Fin 7) → EuclideanSpace ℝ (Fin 7)}
    (hu : IsStableLink 6 6 u) :
    linkEnergy u * ‖sphereAverage u‖ ^ 2 ≤
      (355 / 32 - 7 * linkEnergy u / 12) / 14 *
        (linkEnergy u - 6 + 6 * ‖sphereAverage u‖ ^ 2) := by
  have h := energy_mean_le_of_six_le le_rfl hu
  norm_num at h
  linarith only [h]

end HarmonicMap
