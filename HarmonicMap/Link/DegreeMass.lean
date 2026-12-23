module

public import HarmonicMap.Link.ArrayCurrent
public import HarmonicMap.Link.Residual
public import HarmonicMap.Sphere.QuadraticMoment

/-!
# The masses of a function in degrees zero, one and at least two

`‖Π₀ g‖² = (∫ g)²`, `‖Π₁ g‖² = (d + 1) |∫ g ξ|²`, the sums over the remaining degrees, and their
values for the components `u · b` of a map on the sphere. Used for the weights by degree in
`main.tex` II.1 (lines 965–975 and 1146–1149).
-/

open MeasureTheory Metric
open scoped ContDiff Laplacian RealInnerProductSpace

@[expose] public section

namespace HarmonicMap

/-- `ℝ^{n+1}`, the ambient space of `S^n`. -/
local notation "𝔼 " n:max => EuclideanSpace ℝ (Fin (n + 1))

variable {d k : ℕ}

/-- Parseval for two smooth functions, by degrees. -/
theorem hasSum_inner_harmonicProj {f g : (𝔼 d) → ℝ} (hf : ContDiffOn ℝ ∞ (homExt f) {0}ᶜ)
    (hg : ContDiffOn ℝ ∞ (homExt g) {0}ᶜ) :
    HasSum (fun j => ⟪harmonicProj d j (fun ξ => f ξ), harmonicProj d j (fun ξ => g ξ)⟫)
      (∫ ξ, f ξ * g ξ ∂(sphereMeasure (𝔼 d))) := by
  have hF : MemLp (fun ξ : sphere (0 : 𝔼 d) 1 => f ξ) 2 (sphereMeasure (𝔼 d)) :=
    memLp_sphere_of_continuousOn_homExt d f hf.continuousOn
  have hG : MemLp (fun ξ : sphere (0 : 𝔼 d) 1 => g ξ) 2 (sphereMeasure (𝔼 d)) :=
    memLp_sphere_of_continuousOn_homExt d g hg.continuousOn
  have h := hasSum_inner_starProjection (hF.toLp _) (hG.toLp _)
  rw [inner_eq_integral_of_aeeq _ _ hF.coeFn_toLp hG.coeFn_toLp] at h
  simp only [← harmonicProj_of_ae_eq hF.coeFn_toLp.symm,
    ← harmonicProj_of_ae_eq hG.coeFn_toLp.symm] at h
  exact h

/-- `Π₀ g` is the mean of `g` times a unit element. -/
theorem exists_harmonicProj_zero (d : ℕ) :
    ∃ φ : Lp ℝ 2 (sphereMeasure (𝔼 d)), ⟪φ, φ⟫ = 1 ∧
      ∀ g : (𝔼 d) → ℝ, ContDiffOn ℝ ∞ (homExt g) {0}ᶜ →
        harmonicProj d 0 (fun ξ => g ξ) = (∫ ξ, g ξ ∂(sphereMeasure (𝔼 d))) • φ := by
  have hP : (1 : MvPolynomial (Fin (d + 1)) ℝ).IsHomogeneous 0 := MvPolynomial.isHomogeneous_one _ _
  obtain ⟨φ, hφ, hφ1⟩ := exists_mem_of_harmonicPoly hP (by simp)
  have hφn : ⟪φ, φ⟫ = 1 := by
    rw [inner_eq_integral_of_aeeq φ φ hφ1 hφ1]
    simp
  refine ⟨φ, hφn, fun g hg => ?_⟩
  have hm : MemLp (fun ξ : sphere (0 : 𝔼 d) 1 => g ξ) 2 (sphereMeasure (𝔼 d)) :=
    memLp_sphere_of_continuousOn_homExt d g hg.continuousOn
  have h1 := inner_harmonicProj_eq_integral hφ hφ1 hm
  have hw := harmonicProj_mem d 0 (fun ξ : sphere (0 : 𝔼 d) 1 => g ξ)
  -- `H₀` is one-dimensional
  obtain ⟨P, hP0, -, hψP⟩ := exists_harmonicPoly_of_mem hw
  obtain ⟨c, hc⟩ := evalPoly_homogeneous_zero_const d P hP0
  have hcφ : harmonicProj d 0 (fun ξ : sphere (0 : 𝔼 d) 1 => g ξ) = c • φ := by
    refine Lp.ext ?_
    filter_upwards [hψP, hφ1, Lp.coeFn_smul c φ] with ξ e1 e2 e3
    rw [e1, e3, Pi.smul_apply, e2, hc]
    simp
  rw [hcφ, real_inner_smul_right, hφn, mul_one] at h1
  rw [hcφ, h1]
  simp

/-- `‖Π₀ g‖² = (∫ g)²`. -/
theorem harmonicComponentSq_zero {g : (𝔼 d) → ℝ} (hg : ContDiffOn ℝ ∞ (homExt g) {0}ᶜ) :
    harmonicComponentSq d 0 g = (∫ ξ, g ξ ∂(sphereMeasure (𝔼 d))) ^ 2 := by
  obtain ⟨φ, h1, h2⟩ := exists_harmonicProj_zero d
  rw [harmonicComponentSq_eq_normSq, h2 g hg, ← real_inner_self_eq_norm_sq, real_inner_smul_left,
    real_inner_smul_right, h1]
  ring

/-- `‖Π₁ g‖² = (d + 1) |∫ g ξ|²`. -/
theorem harmonicComponentSq_one {g : (𝔼 d) → ℝ} (hg : ContDiffOn ℝ ∞ (homExt g) {0}ᶜ) :
    harmonicComponentSq d 1 g
      = ((d : ℝ) + 1) * ‖∫ ξ, g ξ • (ξ : 𝔼 d) ∂(sphereMeasure (𝔼 d))‖ ^ 2 := by
  have hm : MemLp (fun ξ : sphere (0 : 𝔼 d) 1 => g ξ) 2 (sphereMeasure (𝔼 d)) :=
    memLp_sphere_of_continuousOn_homExt d g hg.continuousOn
  rw [← norm_sq_proj_toLp hm 1, norm_sq_proj_one]
  congr 3
  refine integral_congr_ae ?_
  filter_upwards [hm.coeFn_toLp] with ξ h
  rw [h]

/-- The masses and the energies of degree at least two. -/
theorem hasSum_degree_tail {g : (𝔼 d) → ℝ} (hg : ContDiffOn ℝ ∞ (homExt g) {0}ᶜ) :
    HasSum (fun j : ℕ => harmonicComponentSq d (j + 2) g)
        ((∫ ξ, g ξ ^ 2 ∂(sphereMeasure (𝔼 d))) - harmonicComponentSq d 0 g
          - harmonicComponentSq d 1 g) ∧
      HasSum (fun j : ℕ => sphericalEigenvalue d (j + 2) * harmonicComponentSq d (j + 2) g)
        ((∫ ξ, gradNormSq (homExt g) ξ ∂(sphereMeasure (𝔼 d)))
          - d * harmonicComponentSq d 1 g) := by
  have h1 := sphere_l2_parseval d g hg
  have h2 := sphere_dirichlet_parseval d g hg
  simp only [Real.norm_eq_abs, sq_abs] at h1
  have h1' := (hasSum_nat_add_iff' 2).mpr h1
  have h2' := (hasSum_nat_add_iff' 2).mpr h2
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add] at h1' h2'
  refine ⟨?_, ?_⟩
  · convert h1' using 1; ring
  · convert h2' using 1
    simp only [sphericalEigenvalue]; push_cast; ring

/-- Degrees zero and one of `u · b`. -/
theorem harmonicComponentSq_inner {u : (𝔼 d) → 𝔼 k} (hu : ContDiffOn ℝ ∞ (homExt u) {0}ᶜ)
    (b : 𝔼 k) :
    harmonicComponentSq d 0 (fun ξ => ⟪u ξ, b⟫) = ⟪sphereAverage u, b⟫ ^ 2 ∧
      harmonicComponentSq d 1 (fun ξ => ⟪u ξ, b⟫)
        = ‖(firstHarmonic u).adjoint b‖ ^ 2 / (d + 1) := by
  have hs : ContDiffOn ℝ ∞ (homExt fun ξ => (⟪u ξ, b⟫ : ℝ)) {0}ᶜ :=
    ContDiffOn.inner ℝ hu contDiffOn_const
  have hd : (0 : ℝ) < d + 1 := by positivity
  have hcu : Continuous fun ξ : sphere (0 : 𝔼 d) 1 => u ξ :=
    continuous_sphere_restrict hu.continuousOn
  refine ⟨?_, ?_⟩
  · rw [harmonicComponentSq_zero hs]
    have h := sphereAverage_inner hu b
    simp only [sphereAverage] at h ⊢
    rw [real_inner_comm, ← h]
    simp only [real_inner_comm]
  · have hv : ∫ ξ, (⟪u ξ, b⟫ : ℝ) • (ξ : 𝔼 d) ∂(sphereMeasure (𝔼 d))
        = ((d : ℝ) + 1)⁻¹ • (firstHarmonic u).adjoint b := by
      refine ext_inner_right ℝ fun a => ?_
      have hint : Integrable (fun ξ : sphere (0 : 𝔼 d) 1 => (⟪u ξ, b⟫ : ℝ) • (ξ : 𝔼 d))
          (sphereMeasure (𝔼 d)) :=
        integrable_sphere_of_continuous d _
          (Continuous.smul (f := fun ξ : sphere (0 : 𝔼 d) 1 => (⟪u ξ, b⟫ : ℝ))
            (hcu.inner continuous_const) continuous_subtype_val)
      rw [real_inner_comm, ← integral_inner hint, real_inner_smul_left,
        ContinuousLinearMap.adjoint_inner_left, real_inner_comm,
        ← div_eq_inv_mul, ← sphere_integral_inner_mul_inner hu a b]
      refine integral_congr_ae (Filter.Eventually.of_forall fun ξ => ?_)
      simp only [real_inner_smul_right, real_inner_comm a]
      ring
    rw [harmonicComponentSq_one hs, hv, norm_smul, mul_pow, Real.norm_eq_abs, sq_abs]
    field_simp

/-- `∫ (u · b)²` and the energy of `u · b`, by the mean, the first harmonic and the residual. -/
theorem integral_component_eq {u : (𝔼 d) → 𝔼 k} (hu : IsSmoothLink d k u)
    (hharm : IsHarmonicMapOn (homExt u) (sphere 0 1)) (b : 𝔼 k) :
    ∫ ξ, ⟪u ξ, b⟫ ^ 2 ∂(sphereMeasure (𝔼 d))
        = ⟪sphereAverage u, b⟫ ^ 2 + ‖(firstHarmonic u).adjoint b‖ ^ 2 / (d + 1)
          + residualMass u b ∧
      ∫ ξ, gradNormSq (homExt fun ζ => (⟪u ζ, b⟫ : ℝ)) ξ ∂(sphereMeasure (𝔼 d))
        = (d : ℝ) / (d + 1) * ‖(firstHarmonic u).adjoint b‖ ^ 2
          + 2 * ((d : ℝ) + 1) * residualMass u b + residualExcess u b := by
  have hs : ContDiffOn ℝ ∞ (homExt fun ζ => (⟪b, u ζ⟫ : ℝ)) ({0}ᶜ : Set (𝔼 d)) :=
    contDiffOn_const.inner ℝ hu.contDiffOn
  simp only [real_inner_comm b]
  refine ⟨?_, ?_⟩
  · have h := sphere_pythagoras d (fun ζ => (⟪b, u ζ⟫ : ℝ)) hs
    simp only [sphereAverage_inner hu.contDiffOn, firstHarmonic_inner hu.contDiffOn,
      Real.norm_eq_abs, sq_abs, integral_inner_CLM_sq] at h
    have hres : ∀ η : 𝔼 d, (⟪b, u η⟫ : ℝ) - ⟪b, sphereAverage u⟫ - ⟪b, firstHarmonic u η⟫
        = ⟪b, linkResidual u η⟫ := fun η => by
      rw [linkResidual, inner_sub_right, inner_sub_right]
    simp only [hres] at h
    rw [residualMass]
    linarith
  · rw [rellich_inner_link u hu hharm b, integral_gradNormSq_mul_inner_sq hu hharm b]

/-- The degrees `j ≥ 2` of `u · b` on `S⁶`, weighted by `j`: since `j - 2 ≤ .1 (λ_j - 14)`, the sum
is at most `2 R + .1 X` for the mass `R` and the excess `X` of the residual. -/
theorem tsum_degree_mul_le {u : (𝔼 6) → 𝔼 k} (hu : IsSmoothLink 6 k u)
    (hharm : IsHarmonicMapOn (homExt u) (sphere 0 1)) (b : 𝔼 k) :
    ∑' j : ℕ, ((j : ℝ) + 2) * harmonicComponentSq 6 (j + 2) (fun ξ => ⟪u ξ, b⟫)
      ≤ 2 * residualMass u b + 0.1 * residualExcess u b := by
  have hs : ContDiffOn ℝ ∞ (homExt fun ξ => (⟪u ξ, b⟫ : ℝ)) {0}ᶜ :=
    ContDiffOn.inner ℝ hu.contDiffOn contDiffOn_const
  obtain ⟨h1, h2⟩ := hasSum_degree_tail (d := 6) hs
  obtain ⟨h3, h4⟩ := harmonicComponentSq_inner (d := 6) hu.contDiffOn b
  obtain ⟨h5, h6⟩ := integral_component_eq (d := 6) hu hharm b
  have h7 := (h1.mul_left 0.6).add (h2.mul_left 0.1)
  have hle : ∀ j : ℕ, ((j : ℝ) + 2) * harmonicComponentSq 6 (j + 2) (fun ξ => (⟪u ξ, b⟫ : ℝ))
      ≤ 0.6 * harmonicComponentSq 6 (j + 2) (fun ξ => (⟪u ξ, b⟫ : ℝ))
        + 0.1 * (sphericalEigenvalue 6 (j + 2)
          * harmonicComponentSq 6 (j + 2) (fun ξ => (⟪u ξ, b⟫ : ℝ))) := by
    intro j
    have hc := harmonicComponentSq_nonneg 6 (j + 2) (fun ξ => (⟪u ξ, b⟫ : ℝ))
    have hj : ((j : ℝ) + 2) ≤ 0.6 + 0.1 * sphericalEigenvalue 6 (j + 2) := by
      have h : (j : ℝ) ≤ (j : ℝ) ^ 2 := by
        exact_mod_cast Nat.le_self_pow two_ne_zero j
      simp only [sphericalEigenvalue]; push_cast; nlinarith
    nlinarith [mul_le_mul_of_nonneg_right hj hc]
  have hsum : Summable fun j : ℕ => ((j : ℝ) + 2)
      * harmonicComponentSq 6 (j + 2) (fun ξ => (⟪u ξ, b⟫ : ℝ)) :=
    Summable.of_nonneg_of_le
      (fun j => mul_nonneg (by positivity) (harmonicComponentSq_nonneg _ _ _)) hle h7.summable
  refine (hasSum_le hle hsum.hasSum h7).trans (le_of_eq ?_)
  rw [h3, h4, h5, h6]
  push_cast
  ring

/-- Scaling of the residual quantities. -/
theorem residual_smul {u : (𝔼 6) → 𝔼 k} (hu : IsSmoothLink 6 k u)
    (hharm : IsHarmonicMapOn (homExt u) (sphere 0 1)) (c : ℝ) (b : 𝔼 k) :
    residualMass u (c • b) = c ^ 2 * residualMass u b ∧
      residualExcess u (c • b) = c ^ 2 * residualExcess u b := by
  have h1 : residualMass u (c • b) = c ^ 2 * residualMass u b := by
    simp only [residualMass, real_inner_smul_left, mul_pow, integral_const_mul]
  refine ⟨h1, ?_⟩
  have h2 := integral_gradNormSq_mul_inner_sq (d := 6) hu hharm (c • b)
  have h3 := integral_gradNormSq_mul_inner_sq (d := 6) hu hharm b
  have h4 : ∫ ξ, gradNormSq (homExt u) ξ * ⟪c • b, u ξ⟫ ^ 2 ∂(sphereMeasure (𝔼 6))
      = c ^ 2 * ∫ ξ, gradNormSq (homExt u) ξ * ⟪b, u ξ⟫ ^ 2 ∂(sphereMeasure (𝔼 6)) := by
    rw [← integral_const_mul]
    refine integral_congr_ae (Filter.Eventually.of_forall fun ξ => ?_)
    simp only [real_inner_smul_left]; ring
  rw [h4, h3, h1, map_smul, norm_smul, mul_pow, Real.norm_eq_abs, sq_abs] at h2
  linarith

/-- `8 R(b) + X(b) ≤ |b|² (E - 6 (1 - |ū|²))`: each target direction carries at most the total
(`main.tex` line 975). -/
theorem residual_le_total {u : (𝔼 6) → 𝔼 k} (hu : IsSmoothLink 6 k u)
    (hharm : IsHarmonicMapOn (homExt u) (sphere 0 1)) (b : 𝔼 k) :
    0 ≤ 8 * residualMass u b + residualExcess u b ∧
    8 * residualMass u b + residualExcess u b
      ≤ ‖b‖ ^ 2 * ((∫ ξ, gradNormSq (homExt u) ξ ∂(sphereMeasure (𝔼 6)))
        - 6 * (1 - ‖sphereAverage u‖ ^ 2)) := by
  have hsm := hu.contDiffOn
  have hnn : ∀ b : 𝔼 k, 0 ≤ 8 * residualMass u b + residualExcess u b := fun b =>
    add_nonneg (mul_nonneg (by norm_num) (residualMass_nonneg b)) (residualExcess_nonneg hsm b)
  refine ⟨hnn b, ?_⟩
  -- the sum over an orthonormal basis
  have hsum : ∀ B : OrthonormalBasis (Fin (k + 1)) ℝ (𝔼 k),
      ∑ i, (8 * residualMass u (B i) + residualExcess u (B i))
        = (∫ ξ, gradNormSq (homExt u) ξ ∂(sphereMeasure (𝔼 6)))
          - 6 * (1 - ‖sphereAverage u‖ ^ 2) := by
    intro B
    have h1 := sum_residualMass (d := 6) hsm B
    have h2 := sum_residualExcess (d := 6) hsm B
    have h3 := sphere_pythagoras 6 u hsm
    have h4 : ∫ ξ, ‖u ξ‖ ^ 2 ∂(sphereMeasure (𝔼 6)) = 1 := by
      have h5 : ∀ ξ : sphere (0 : 𝔼 6) 1, ‖u ξ‖ ^ 2 = 1 := fun ξ => by
        rw [mem_sphere_zero_iff_norm.mp (hu.mapsTo_sphere ξ ξ.2), one_pow]
      simp only [h5]; simp
    rw [h4] at h3
    rw [Finset.sum_add_distrib, ← Finset.mul_sum, h1, h2]
    simp only [linkResidual]
    push_cast
    linarith
  rcases eq_or_ne b 0 with rfl | hb
  · have h0 : residualMass u (0 : 𝔼 k) = 0 := by simp [residualMass]
    have h1 : residualExcess u (0 : 𝔼 k) = 0 := by
      have h2 := integral_gradNormSq_mul_inner_sq (d := 6) hu hharm (0 : 𝔼 k)
      simpa [h0] using h2.symm
    simp [h0, h1]
  · have hbn : ‖b‖ ≠ 0 := norm_ne_zero_iff.mpr hb
    have hv : Orthonormal ℝ (({0} : Set (Fin (k + 1))).domRestrict fun _ => ‖b‖⁻¹ • b) := by
      rw [orthonormal_iff_ite]
      rintro ⟨i, hi⟩ ⟨j, hj⟩
      obtain rfl : i = 0 := hi
      obtain rfl : j = 0 := hj
      rw [Set.domRestrict_apply, real_inner_self_eq_norm_sq, norm_smul, norm_inv, norm_norm,
        inv_mul_cancel₀ hbn]
      simp
    obtain ⟨B, hB⟩ := hv.exists_orthonormalBasis_extension_of_card_eq (by simp)
    have hB0 : B 0 = ‖b‖⁻¹ • b := hB 0 rfl
    have h1 := Finset.single_le_sum (fun i _ => hnn (B i)) (Finset.mem_univ (0 : Fin (k + 1)))
    rw [hsum B] at h1
    obtain ⟨h2, h3⟩ := residual_smul hu hharm ‖b‖ (B 0)
    rw [hB0, smul_smul, mul_inv_cancel₀ hbn, one_smul, ← hB0] at h2 h3
    rw [h2, h3]
    have h4 := mul_le_mul_of_nonneg_left h1 (sq_nonneg ‖b‖)
    linarith

end HarmonicMap
