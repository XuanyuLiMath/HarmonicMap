module

public import HarmonicMap.Defs.RoundHarmonics
public import HarmonicMap.Defs.Calculus
public import HarmonicMap.Sphere.Measure
public import HarmonicMap.Sphere.Moments
public import HarmonicMap.Defs.Harmonics
public import HarmonicMap.Calculus.HomExt

/-!
# Degree-one spherical harmonics

The restriction of a linear map to `S^d` is an eigenfunction of the (extrinsic) sphere Laplacian
with eigenvalue `-d` (`main.tex` line 303, `λ₁ = d`), and `firstHarmonic` is the `L²` projection
onto degree-one harmonics (`main.tex` line 344).
-/

open MeasureTheory Metric
open scoped ContDiff RealInnerProductSpace Laplacian

@[expose] public section

namespace HarmonicMap

/-- Pointwise formula for the first harmonic: `v y = (dim E) ∫ ⟪ξ, y⟫ u ξ`. -/
theorem firstHarmonic_apply {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasureSpace E] [BorelSpace E] {F : Type*} [NormedAddCommGroup F]
    [InnerProductSpace ℝ F] [FiniteDimensional ℝ F] (u : E → F)
    (hu : Continuous (fun ξ : sphere (0 : E) 1 => u (ξ : E))) (y : E) :
    firstHarmonic u y
      = (Module.finrank ℝ E : ℝ) • ∫ ξ, ⟪(ξ : E), y⟫ • u (ξ : E) ∂(sphereMeasure E) := by
  -- The sphere subtype is compact (`E` finite-dimensional).
  have hcs : CompactSpace (sphere (0 : E) 1) :=
    isCompact_iff_compactSpace.mp (isCompact_sphere 0 1)
  -- `sphereMeasure E` is a finite measure: its total mass is `a⁻¹ * a ≤ 1`.
  have hfin : IsFiniteMeasure (sphereMeasure E) := by
    refine ⟨?_⟩
    rw [sphereMeasure, smul_apply, smul_eq_mul]
    refine lt_of_le_of_lt ?_ ENNReal.one_lt_top
    rcases eq_or_ne ((volume : Measure E).toSphere Set.univ) 0 with h0 | h0
    · rw [h0]; simp
    · rcases eq_or_ne ((volume : Measure E).toSphere Set.univ) ⊤ with ht | ht
      · rw [ht]; simp
      · rw [ENNReal.inv_mul_cancel h0 ht]
  -- Continuity of the CLM-valued integrand `φ ξ = (innerSL ℝ ξ).smulRight (u ξ)`.
  have h1 : Continuous (fun ξ : sphere (0 : E) 1 => innerSL ℝ (ξ : E)) :=
    (innerSL ℝ).continuous.comp continuous_subtype_val
  have hφ_cont : Continuous
      (fun ξ : sphere (0 : E) 1 => (innerSL ℝ (ξ : E)).smulRight (u (ξ : E))) := by
    have h2 : Continuous (fun ξ : sphere (0 : E) 1 =>
        (ContinuousLinearMap.smulRightL ℝ E F) (innerSL ℝ (ξ : E))) :=
      (ContinuousLinearMap.smulRightL ℝ E F).continuous.comp h1
    simpa only [ContinuousLinearMap.smulRightL_apply_apply] using h2.clm_apply hu
  -- Integrability from continuity + compact support + finite measure.
  have hφ_int : Integrable
      (fun ξ : sphere (0 : E) 1 => (innerSL ℝ (ξ : E)).smulRight (u (ξ : E)))
      (sphereMeasure E) :=
    hφ_cont.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  -- Unfold `firstHarmonic`, apply the CLM at `y`, and swap application past the integral.
  unfold firstHarmonic
  rw [smul_apply, ContinuousLinearMap.integral_apply hφ_int]
  simp only [ContinuousLinearMap.smulRight_apply, innerSL_apply_apply]

/-- `Δ (homExt L) ξ = -(dim E - 1) • L ξ` on the unit sphere, for a continuous linear map `L`. -/
theorem laplacian_homExt_linear {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F]
    (L : E →L[ℝ] F) (ξ : E) (hξ : ξ ∈ sphere (0 : E) 1) :
    Δ (homExt (fun x => L x)) ξ = (-((Module.finrank ℝ E : ℝ) - 1)) • L ξ := by
  sorry

/-- `firstHarmonic` kills the mean and reproduces the degree-one moments of `u`. -/
theorem firstHarmonic_projection (d : ℕ) {F : Type*} [NormedAddCommGroup F]
    [InnerProductSpace ℝ F] [FiniteDimensional ℝ F] (u : EuclideanSpace ℝ (Fin (d + 1)) → F)
    (hu : ContDiffOn ℝ ∞ (homExt u) {0}ᶜ) :
    (∫ ξ, firstHarmonic u ξ ∂(sphereMeasure (EuclideanSpace ℝ (Fin (d + 1)))) = 0) ∧
    (∀ a : EuclideanSpace ℝ (Fin (d + 1)),
      ∫ ξ, ⟪(ξ : EuclideanSpace ℝ (Fin (d + 1))), a⟫ • firstHarmonic u ξ
          ∂(sphereMeasure (EuclideanSpace ℝ (Fin (d + 1))))
        = ∫ ξ, ⟪(ξ : EuclideanSpace ℝ (Fin (d + 1))), a⟫ • u ξ
          ∂(sphereMeasure (EuclideanSpace ℝ (Fin (d + 1))))) := by
  -- Continuity of `ξ ↦ u ξ` on the compact sphere subtype (for `firstHarmonic_apply`).
  have hu_cont : Continuous
      (fun ξ : sphere (0 : EuclideanSpace ℝ (Fin (d + 1))) 1 => u ξ) :=
    continuous_sphere_restrict hu.continuousOn
  -- `dim E = d + 1` as a real scalar.
  have hfr : (Module.finrank ℝ (EuclideanSpace ℝ (Fin (d + 1))) : ℝ) = (d : ℝ) + 1 := by
    rw [finrank_euclideanSpace_fin]; push_cast; ring
  have hd1 : ((d : ℝ) + 1) ≠ 0 := by positivity
  -- `ξ ↦ ↑ξ` is integrable on the (compact) sphere subtype.
  have hintId : Integrable
      (fun ξ : sphere (0 : EuclideanSpace ℝ (Fin (d + 1))) 1 =>
        (ξ : EuclideanSpace ℝ (Fin (d + 1))))
      (sphereMeasure (EuclideanSpace ℝ (Fin (d + 1)))) :=
    integrable_sphere_of_continuous d _ continuous_subtype_val
  refine ⟨?_, ?_⟩
  · -- Part 1: `∫ v = firstHarmonic u (∫ ↑ξ dσ) = firstHarmonic u 0 = 0`, since the vector
    -- mean of the sphere vanishes (`sphere_inner_mean_zero` against every direction).
    have hmean : (∫ ξ, (ξ : EuclideanSpace ℝ (Fin (d + 1)))
        ∂(sphereMeasure (EuclideanSpace ℝ (Fin (d + 1))))) = 0 := by
      refine integral_eq_zero_of_forall_integral_inner_eq_zero ℝ _ hintId (fun c => ?_)
      simp_rw [← real_inner_comm c]
      exact sphere_inner_mean_zero d c
    rw [ContinuousLinearMap.integral_comp_comm _ hintId, hmean, map_zero]
  · -- Part 2: `∫ ⟪ξ,a⟫•v = firstHarmonic u (∫ ⟪ξ,a⟫•ξ) = firstHarmonic u ((d+1)⁻¹•a)
    -- = (d+1)⁻¹•firstHarmonic u a = ∫ ⟪ξ,a⟫•u`, using the second sphere moment.
    intro a
    -- `ξ ↦ ⟪↑ξ, a⟫ • ↑ξ` is integrable.
    have cont_inner : Continuous
        (fun ξ : sphere (0 : EuclideanSpace ℝ (Fin (d + 1))) 1 =>
          ⟪(ξ : EuclideanSpace ℝ (Fin (d + 1))), a⟫) :=
      continuous_subtype_val.inner continuous_const
    have hintM : Integrable
        (fun ξ : sphere (0 : EuclideanSpace ℝ (Fin (d + 1))) 1 =>
          ⟪(ξ : EuclideanSpace ℝ (Fin (d + 1))), a⟫ • (ξ : EuclideanSpace ℝ (Fin (d + 1))))
        (sphereMeasure (EuclideanSpace ℝ (Fin (d + 1)))) :=
      integrable_sphere_of_continuous d _ (cont_inner.smul continuous_subtype_val)
    -- The weighted vector mean: `∫ ⟪↑ξ,a⟫ • ↑ξ = (d+1)⁻¹ • a` (test against every `b`).
    have hMaval : (∫ ξ, ⟪(ξ : EuclideanSpace ℝ (Fin (d + 1))), a⟫ •
          (ξ : EuclideanSpace ℝ (Fin (d + 1)))
          ∂(sphereMeasure (EuclideanSpace ℝ (Fin (d + 1))))) = ((d : ℝ) + 1)⁻¹ • a := by
      refine ext_inner_right ℝ (fun b => ?_)
      have h1 : ⟪(∫ ξ, ⟪(ξ : EuclideanSpace ℝ (Fin (d + 1))), a⟫ •
            (ξ : EuclideanSpace ℝ (Fin (d + 1)))
            ∂(sphereMeasure (EuclideanSpace ℝ (Fin (d + 1))))), b⟫
          = ∫ ξ, ⟪(ξ : EuclideanSpace ℝ (Fin (d + 1))), a⟫ *
              ⟪(ξ : EuclideanSpace ℝ (Fin (d + 1))), b⟫
            ∂(sphereMeasure (EuclideanSpace ℝ (Fin (d + 1)))) := by
        rw [real_inner_comm, ← integral_inner hintM b]
        refine integral_congr_ae (Filter.Eventually.of_forall (fun ξ => ?_))
        simp only [real_inner_smul_right]
        rw [real_inner_comm b]
      rw [h1, sphere_inner_moment d a b, real_inner_smul_left]
      ring
    -- Pull the linear map out of the weighted integral.
    have hLHS : (∫ ξ, ⟪(ξ : EuclideanSpace ℝ (Fin (d + 1))), a⟫ • firstHarmonic u ξ
          ∂(sphereMeasure (EuclideanSpace ℝ (Fin (d + 1)))))
        = firstHarmonic u (∫ ξ, ⟪(ξ : EuclideanSpace ℝ (Fin (d + 1))), a⟫ •
            (ξ : EuclideanSpace ℝ (Fin (d + 1)))
            ∂(sphereMeasure (EuclideanSpace ℝ (Fin (d + 1))))) := by
      rw [← ContinuousLinearMap.integral_comp_comm _ hintM]
      refine integral_congr_ae (Filter.Eventually.of_forall (fun ξ => ?_))
      simp only [map_smul]
    rw [hLHS, hMaval, map_smul, firstHarmonic_apply u hu_cont a, hfr, smul_smul,
      inv_mul_cancel₀ hd1, one_smul]

/-- The residual `w = u - ū - v` is `L²`-orthogonal to constants and to linear forms. -/
theorem firstHarmonic_residual_moments (d : ℕ) {F : Type*} [NormedAddCommGroup F]
    [InnerProductSpace ℝ F] [FiniteDimensional ℝ F]
    (u : EuclideanSpace ℝ (Fin (d + 1)) → F) (hu : ContDiffOn ℝ ∞ (homExt u) {0}ᶜ) :
    (∫ ξ, (u ξ - sphereAverage u - firstHarmonic u ξ)
        ∂(sphereMeasure (EuclideanSpace ℝ (Fin (d + 1)))) = 0) ∧
    (∀ a : EuclideanSpace ℝ (Fin (d + 1)),
      ∫ ξ, ⟪(ξ : EuclideanSpace ℝ (Fin (d + 1))), a⟫ •
          (u ξ - sphereAverage u - firstHarmonic u ξ)
          ∂(sphereMeasure (EuclideanSpace ℝ (Fin (d + 1)))) = 0) := by
  -- Continuity of `u` and `v = firstHarmonic u` on the compact sphere subtype.
  have hu_cont : Continuous
      (fun ξ : sphere (0 : EuclideanSpace ℝ (Fin (d + 1))) 1 => u ξ) :=
    continuous_sphere_restrict hu.continuousOn
  have hv_cont : Continuous
      (fun ξ : sphere (0 : EuclideanSpace ℝ (Fin (d + 1))) 1 => firstHarmonic u ξ) :=
    (firstHarmonic u).continuous.comp continuous_subtype_val
  -- Integrability of `u`, the constant mean `ū`, and `v` for the finite sphere measure.
  have iu : Integrable
      (fun ξ : sphere (0 : EuclideanSpace ℝ (Fin (d + 1))) 1 =>
        u (ξ : EuclideanSpace ℝ (Fin (d + 1))))
      (sphereMeasure (EuclideanSpace ℝ (Fin (d + 1)))) :=
    integrable_sphere_of_continuous d _ hu_cont
  have ic : Integrable
      (fun _ : sphere (0 : EuclideanSpace ℝ (Fin (d + 1))) 1 => sphereAverage u)
      (sphereMeasure (EuclideanSpace ℝ (Fin (d + 1)))) := integrable_const _
  have iv : Integrable
      (fun ξ : sphere (0 : EuclideanSpace ℝ (Fin (d + 1))) 1 => firstHarmonic u ξ)
      (sphereMeasure (EuclideanSpace ℝ (Fin (d + 1)))) :=
    integrable_sphere_of_continuous d _ hv_cont
  -- `∫ u = ū` by definition of `sphereAverage`.
  have hbar : (∫ ξ, u (ξ : EuclideanSpace ℝ (Fin (d + 1)))
      ∂(sphereMeasure (EuclideanSpace ℝ (Fin (d + 1))))) = sphereAverage u := rfl
  refine ⟨?_, ?_⟩
  · -- Part 1: `∫ (u − ū − v) = ū − ū − 0 = 0`.
    have iuc : Integrable
        (fun ξ : sphere (0 : EuclideanSpace ℝ (Fin (d + 1))) 1 =>
          u (ξ : EuclideanSpace ℝ (Fin (d + 1))) - sphereAverage u)
        (sphereMeasure (EuclideanSpace ℝ (Fin (d + 1)))) := iu.sub ic
    rw [integral_sub iuc iv, integral_sub iu ic, integral_const, probReal_univ, one_smul, hbar,
      (firstHarmonic_projection d u hu).1]
    abel
  · -- Part 2: `∫ ⟪ξ,a⟫•(u − ū − v) = X − 0 − X = 0`.
    intro a
    have cont_inner : Continuous
        (fun ξ : sphere (0 : EuclideanSpace ℝ (Fin (d + 1))) 1 =>
          ⟪(ξ : EuclideanSpace ℝ (Fin (d + 1))), a⟫) :=
      continuous_subtype_val.inner continuous_const
    have iwu : Integrable
        (fun ξ : sphere (0 : EuclideanSpace ℝ (Fin (d + 1))) 1 =>
          ⟪(ξ : EuclideanSpace ℝ (Fin (d + 1))), a⟫ • u (ξ : EuclideanSpace ℝ (Fin (d + 1))))
        (sphereMeasure (EuclideanSpace ℝ (Fin (d + 1)))) :=
      integrable_sphere_of_continuous d _ (cont_inner.smul hu_cont)
    have iwc : Integrable
        (fun ξ : sphere (0 : EuclideanSpace ℝ (Fin (d + 1))) 1 =>
          ⟪(ξ : EuclideanSpace ℝ (Fin (d + 1))), a⟫ • sphereAverage u)
        (sphereMeasure (EuclideanSpace ℝ (Fin (d + 1)))) :=
      integrable_sphere_of_continuous d _ (cont_inner.smul continuous_const)
    have iwv : Integrable
        (fun ξ : sphere (0 : EuclideanSpace ℝ (Fin (d + 1))) 1 =>
          ⟪(ξ : EuclideanSpace ℝ (Fin (d + 1))), a⟫ •
            firstHarmonic u (ξ : EuclideanSpace ℝ (Fin (d + 1))))
        (sphereMeasure (EuclideanSpace ℝ (Fin (d + 1)))) :=
      integrable_sphere_of_continuous d _ (cont_inner.smul hv_cont)
    have iwuc : Integrable
        (fun ξ : sphere (0 : EuclideanSpace ℝ (Fin (d + 1))) 1 =>
          ⟪(ξ : EuclideanSpace ℝ (Fin (d + 1))), a⟫ • u (ξ : EuclideanSpace ℝ (Fin (d + 1)))
            - ⟪(ξ : EuclideanSpace ℝ (Fin (d + 1))), a⟫ • sphereAverage u)
        (sphereMeasure (EuclideanSpace ℝ (Fin (d + 1)))) := iwu.sub iwc
    -- The constant-weighted term vanishes: `∫ ⟪ξ,a⟫•ū = (∫ ⟪ξ,a⟫)•ū = 0•ū = 0`.
    have hconst : (∫ ξ, ⟪(ξ : EuclideanSpace ℝ (Fin (d + 1))), a⟫ • sphereAverage u
        ∂(sphereMeasure (EuclideanSpace ℝ (Fin (d + 1))))) = (0 : F) := by
      rw [integral_smul_const, sphere_inner_mean_zero d a, zero_smul]
    simp only [smul_sub]
    rw [integral_sub iwuc iwv, integral_sub iwu iwc, hconst, (firstHarmonic_projection d u hu).2 a]
    abel

/-- The first harmonic `v` is `L²`-orthogonal to the residual `w = u - ū - v`. -/
theorem firstHarmonic_inner_residual_zero (d : ℕ) {F : Type*} [NormedAddCommGroup F]
    [InnerProductSpace ℝ F] [FiniteDimensional ℝ F]
    (u : EuclideanSpace ℝ (Fin (d + 1)) → F) (hu : ContDiffOn ℝ ∞ (homExt u) {0}ᶜ) :
    ∫ ξ, ⟪firstHarmonic u ξ, u ξ - sphereAverage u - firstHarmonic u ξ⟫
        ∂(sphereMeasure (EuclideanSpace ℝ (Fin (d + 1)))) = 0 := by
  -- Standard orthonormal basis of the domain: `v ξ = ∑ i ⟪ξ, bᵢ⟫ • v bᵢ`, so the ξ-dependence
  -- of the first slot becomes scalar weights that commute past the `w`-moment integral.
  set b := stdOrthonormalBasis ℝ (EuclideanSpace ℝ (Fin (d + 1))) with hb
  -- Continuity of `u`, `v = firstHarmonic u` and the residual `w` on the compact sphere subtype.
  have hu_cont : Continuous
      (fun ξ : sphere (0 : EuclideanSpace ℝ (Fin (d + 1))) 1 =>
        u (ξ : EuclideanSpace ℝ (Fin (d + 1)))) :=
    continuous_sphere_restrict hu.continuousOn
  have hv_cont : Continuous
      (fun ξ : sphere (0 : EuclideanSpace ℝ (Fin (d + 1))) 1 =>
        firstHarmonic u (ξ : EuclideanSpace ℝ (Fin (d + 1)))) :=
    (firstHarmonic u).continuous.comp continuous_subtype_val
  have hw_cont : Continuous
      (fun ξ : sphere (0 : EuclideanSpace ℝ (Fin (d + 1))) 1 =>
        u (ξ : EuclideanSpace ℝ (Fin (d + 1))) - sphereAverage u
          - firstHarmonic u (ξ : EuclideanSpace ℝ (Fin (d + 1)))) :=
    (hu_cont.sub continuous_const).sub hv_cont
  -- For each basis vector `b i`: the scalar-weighted residual and the summand are integrable.
  have hgsmul_cont : ∀ i, Continuous
      (fun ξ : sphere (0 : EuclideanSpace ℝ (Fin (d + 1))) 1 =>
        ⟪(ξ : EuclideanSpace ℝ (Fin (d + 1))), b i⟫ •
          (u (ξ : EuclideanSpace ℝ (Fin (d + 1))) - sphereAverage u
            - firstHarmonic u (ξ : EuclideanSpace ℝ (Fin (d + 1))))) := fun i =>
    (continuous_subtype_val.inner continuous_const).smul hw_cont
  have hgsmul_int : ∀ i, Integrable
      (fun ξ : sphere (0 : EuclideanSpace ℝ (Fin (d + 1))) 1 =>
        ⟪(ξ : EuclideanSpace ℝ (Fin (d + 1))), b i⟫ •
          (u (ξ : EuclideanSpace ℝ (Fin (d + 1))) - sphereAverage u
            - firstHarmonic u (ξ : EuclideanSpace ℝ (Fin (d + 1)))))
      (sphereMeasure (EuclideanSpace ℝ (Fin (d + 1)))) := fun i =>
    integrable_sphere_of_continuous d _ (hgsmul_cont i)
  have hg_int : ∀ i, Integrable
      (fun ξ : sphere (0 : EuclideanSpace ℝ (Fin (d + 1))) 1 =>
        ⟪firstHarmonic u (b i),
          ⟪(ξ : EuclideanSpace ℝ (Fin (d + 1))), b i⟫ •
            (u (ξ : EuclideanSpace ℝ (Fin (d + 1))) - sphereAverage u
              - firstHarmonic u (ξ : EuclideanSpace ℝ (Fin (d + 1))))⟫)
      (sphereMeasure (EuclideanSpace ℝ (Fin (d + 1)))) := fun i =>
    integrable_sphere_of_continuous d _ (continuous_const.inner (hgsmul_cont i))
  -- Pointwise: `⟪v ξ, w ξ⟫ = ∑ i, ⟪v (b i), ⟪ξ, b i⟫ • w ξ⟫` by linearity of `v` in the basis.
  have hpt : ∀ ξ : sphere (0 : EuclideanSpace ℝ (Fin (d + 1))) 1,
      ⟪firstHarmonic u ξ, u ξ - sphereAverage u - firstHarmonic u ξ⟫
        = ∑ i, ⟪firstHarmonic u (b i),
            ⟪(ξ : EuclideanSpace ℝ (Fin (d + 1))), b i⟫ •
              (u (ξ : EuclideanSpace ℝ (Fin (d + 1))) - sphereAverage u
                - firstHarmonic u (ξ : EuclideanSpace ℝ (Fin (d + 1))))⟫ := by
    intro ξ
    have hrepr : firstHarmonic u (ξ : EuclideanSpace ℝ (Fin (d + 1)))
        = ∑ i, ⟪b i, (ξ : EuclideanSpace ℝ (Fin (d + 1)))⟫ • firstHarmonic u (b i) := by
      conv_lhs => rw [← b.sum_repr' (ξ : EuclideanSpace ℝ (Fin (d + 1)))]
      rw [map_sum]
      simp only [map_smul]
    nth_rewrite 1 [hrepr]
    rw [sum_inner]
    refine Finset.sum_congr rfl (fun i _ => ?_)
    rw [real_inner_smul_left, real_inner_smul_right, real_inner_comm (b i)]
  -- Linearity of the integral + the degree-1 residual moment (`firstHarmonic_residual_moments`).
  rw [integral_congr_ae (Filter.Eventually.of_forall hpt),
    integral_finsetSum Finset.univ (fun i _ => hg_int i)]
  refine Finset.sum_eq_zero (fun i _ => ?_)
  rw [integral_inner (hgsmul_int i), (firstHarmonic_residual_moments d u hu).2 (b i),
    inner_zero_right]

/-- `L²` Pythagoras for `u = ū + v + w`: `∫ ‖u‖² - ‖ū‖² = ∫ ‖v‖² + ∫ ‖w‖²`. -/
theorem sphere_pythagoras (d : ℕ) {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F]
    [FiniteDimensional ℝ F] (u : EuclideanSpace ℝ (Fin (d + 1)) → F)
    (hu : ContDiffOn ℝ ∞ (homExt u) {0}ᶜ) :
    (∫ ξ, ‖u ξ‖ ^ 2 ∂(sphereMeasure (EuclideanSpace ℝ (Fin (d + 1))))) -
        ‖sphereAverage u‖ ^ 2
      = (∫ ξ, ‖firstHarmonic u ξ‖ ^ 2 ∂(sphereMeasure (EuclideanSpace ℝ (Fin (d + 1))))) +
        ∫ ξ, ‖u ξ - sphereAverage u - firstHarmonic u ξ‖ ^ 2
          ∂(sphereMeasure (EuclideanSpace ℝ (Fin (d + 1)))) := by
  -- Pointwise expansion `‖a + b + c‖² = ‖a‖²+‖b‖²+‖c‖²+2⟪a,b⟫+2⟪a,c⟫+2⟪b,c⟫`.
  have expand : ∀ a b c : F,
      ‖a + b + c‖ ^ 2
        = ‖a‖ ^ 2 + ‖b‖ ^ 2 + ‖c‖ ^ 2 + 2 * ⟪a, b⟫ + 2 * ⟪a, c⟫ + 2 * ⟪b, c⟫ := by
    intro a b c
    rw [norm_add_sq_real (a + b) c, norm_add_sq_real a b, inner_add_left]
    ring
  -- Continuity of the mean, first harmonic and residual on the (compact) sphere subtype.
  have hu_cont : Continuous
      (fun ξ : sphere (0 : EuclideanSpace ℝ (Fin (d + 1))) 1 => u ξ) :=
    continuous_sphere_restrict hu.continuousOn
  have hv_cont : Continuous
      (fun ξ : sphere (0 : EuclideanSpace ℝ (Fin (d + 1))) 1 => firstHarmonic u ξ) :=
    (firstHarmonic u).continuous.comp continuous_subtype_val
  have hw_cont : Continuous
      (fun ξ : sphere (0 : EuclideanSpace ℝ (Fin (d + 1))) 1 =>
        u ξ - sphereAverage u - firstHarmonic u ξ) :=
    (hu_cont.sub continuous_const).sub hv_cont
  -- Integrability of each term of the expanded integrand (continuity on a finite measure).
  have iv : Integrable
      (fun ξ : sphere (0 : EuclideanSpace ℝ (Fin (d + 1))) 1 => firstHarmonic u ξ)
      (sphereMeasure (EuclideanSpace ℝ (Fin (d + 1)))) :=
    integrable_sphere_of_continuous d _ hv_cont
  have iw : Integrable
      (fun ξ : sphere (0 : EuclideanSpace ℝ (Fin (d + 1))) 1 =>
        u ξ - sphereAverage u - firstHarmonic u ξ)
      (sphereMeasure (EuclideanSpace ℝ (Fin (d + 1)))) :=
    integrable_sphere_of_continuous d _ hw_cont
  have if1 : Integrable
      (fun _ : sphere (0 : EuclideanSpace ℝ (Fin (d + 1))) 1 => ‖sphereAverage u‖ ^ 2)
      (sphereMeasure (EuclideanSpace ℝ (Fin (d + 1)))) := integrable_const _
  have if2 : Integrable
      (fun ξ : sphere (0 : EuclideanSpace ℝ (Fin (d + 1))) 1 => ‖firstHarmonic u ξ‖ ^ 2)
      (sphereMeasure (EuclideanSpace ℝ (Fin (d + 1)))) :=
    integrable_sphere_of_continuous d _ (hv_cont.norm.pow 2)
  have if3 : Integrable
      (fun ξ : sphere (0 : EuclideanSpace ℝ (Fin (d + 1))) 1 =>
        ‖u ξ - sphereAverage u - firstHarmonic u ξ‖ ^ 2)
      (sphereMeasure (EuclideanSpace ℝ (Fin (d + 1)))) :=
    integrable_sphere_of_continuous d _ (hw_cont.norm.pow 2)
  have if4 : Integrable
      (fun ξ : sphere (0 : EuclideanSpace ℝ (Fin (d + 1))) 1 =>
        2 * ⟪sphereAverage u, firstHarmonic u ξ⟫)
      (sphereMeasure (EuclideanSpace ℝ (Fin (d + 1)))) :=
    (Integrable.const_inner (sphereAverage u) iv).const_mul 2
  have if5 : Integrable
      (fun ξ : sphere (0 : EuclideanSpace ℝ (Fin (d + 1))) 1 =>
        2 * ⟪sphereAverage u, u ξ - sphereAverage u - firstHarmonic u ξ⟫)
      (sphereMeasure (EuclideanSpace ℝ (Fin (d + 1)))) :=
    (Integrable.const_inner (sphereAverage u) iw).const_mul 2
  have if6 : Integrable
      (fun ξ : sphere (0 : EuclideanSpace ℝ (Fin (d + 1))) 1 =>
        2 * ⟪firstHarmonic u ξ, u ξ - sphereAverage u - firstHarmonic u ξ⟫)
      (sphereMeasure (EuclideanSpace ℝ (Fin (d + 1)))) :=
    integrable_sphere_of_continuous d _ (continuous_const.mul (hv_cont.inner hw_cont))
  -- The constant term integrates to itself, the three cross terms to zero (via the children).
  have I1 : (∫ _ξ : sphere (0 : EuclideanSpace ℝ (Fin (d + 1))) 1, ‖sphereAverage u‖ ^ 2
      ∂(sphereMeasure (EuclideanSpace ℝ (Fin (d + 1))))) = ‖sphereAverage u‖ ^ 2 := by
    rw [integral_const, probReal_univ, one_smul]
  have I4 : (∫ ξ, 2 * ⟪sphereAverage u, firstHarmonic u ξ⟫
      ∂(sphereMeasure (EuclideanSpace ℝ (Fin (d + 1))))) = 0 := by
    rw [integral_const_mul, integral_inner iv, (firstHarmonic_projection d u hu).1,
      inner_zero_right, mul_zero]
  have I5 : (∫ ξ, 2 * ⟪sphereAverage u, u ξ - sphereAverage u - firstHarmonic u ξ⟫
      ∂(sphereMeasure (EuclideanSpace ℝ (Fin (d + 1))))) = 0 := by
    rw [integral_const_mul, integral_inner iw, (firstHarmonic_residual_moments d u hu).1,
      inner_zero_right, mul_zero]
  have I6 : (∫ ξ, 2 * ⟪firstHarmonic u ξ, u ξ - sphereAverage u - firstHarmonic u ξ⟫
      ∂(sphereMeasure (EuclideanSpace ℝ (Fin (d + 1))))) = 0 := by
    rw [integral_const_mul, firstHarmonic_inner_residual_zero d u hu, mul_zero]
  -- Rewrite the integrand by the pointwise expansion (`u = ū + v + w`).
  have e1 : (∫ ξ, ‖u ξ‖ ^ 2 ∂(sphereMeasure (EuclideanSpace ℝ (Fin (d + 1)))))
      = ∫ ξ, (‖sphereAverage u‖ ^ 2 + ‖firstHarmonic u ξ‖ ^ 2
          + ‖u ξ - sphereAverage u - firstHarmonic u ξ‖ ^ 2
          + 2 * ⟪sphereAverage u, firstHarmonic u ξ⟫
          + 2 * ⟪sphereAverage u, u ξ - sphereAverage u - firstHarmonic u ξ⟫
          + 2 * ⟪firstHarmonic u ξ, u ξ - sphereAverage u - firstHarmonic u ξ⟫)
        ∂(sphereMeasure (EuclideanSpace ℝ (Fin (d + 1)))) := by
    apply integral_congr_ae
    filter_upwards with ξ
    have h := expand (sphereAverage u) (firstHarmonic u ξ)
      (u ξ - sphereAverage u - firstHarmonic u ξ)
    rw [show sphereAverage u + firstHarmonic u ξ
          + (u ξ - sphereAverage u - firstHarmonic u ξ) = u ξ from by abel] at h
    exact h
  -- Partial sums of the first `k` terms, kept in pointwise `fun ξ => …` form so that
  -- `integral_add` can peel one term at a time.
  have hS2 : Integrable
      (fun ξ : sphere (0 : EuclideanSpace ℝ (Fin (d + 1))) 1 =>
        ‖sphereAverage u‖ ^ 2 + ‖firstHarmonic u ξ‖ ^ 2)
      (sphereMeasure (EuclideanSpace ℝ (Fin (d + 1)))) := if1.add if2
  have hS3 : Integrable
      (fun ξ : sphere (0 : EuclideanSpace ℝ (Fin (d + 1))) 1 =>
        ‖sphereAverage u‖ ^ 2 + ‖firstHarmonic u ξ‖ ^ 2
          + ‖u ξ - sphereAverage u - firstHarmonic u ξ‖ ^ 2)
      (sphereMeasure (EuclideanSpace ℝ (Fin (d + 1)))) := hS2.add if3
  have hS4 : Integrable
      (fun ξ : sphere (0 : EuclideanSpace ℝ (Fin (d + 1))) 1 =>
        ‖sphereAverage u‖ ^ 2 + ‖firstHarmonic u ξ‖ ^ 2
          + ‖u ξ - sphereAverage u - firstHarmonic u ξ‖ ^ 2
          + 2 * ⟪sphereAverage u, firstHarmonic u ξ⟫)
      (sphereMeasure (EuclideanSpace ℝ (Fin (d + 1)))) := hS3.add if4
  have hS5 : Integrable
      (fun ξ : sphere (0 : EuclideanSpace ℝ (Fin (d + 1))) 1 =>
        ‖sphereAverage u‖ ^ 2 + ‖firstHarmonic u ξ‖ ^ 2
          + ‖u ξ - sphereAverage u - firstHarmonic u ξ‖ ^ 2
          + 2 * ⟪sphereAverage u, firstHarmonic u ξ⟫
          + 2 * ⟪sphereAverage u, u ξ - sphereAverage u - firstHarmonic u ξ⟫)
      (sphereMeasure (EuclideanSpace ℝ (Fin (d + 1)))) := hS4.add if5
  -- Split the integral of the six-term sum and evaluate each piece.
  rw [e1, integral_add hS5 if6, integral_add hS4 if5, integral_add hS3 if4,
    integral_add hS2 if3, integral_add if1 if2, I1, I4, I5, I6]
  ring


/-- The degree-0 extension of a polynomial restricted to the sphere is smooth off the origin. -/
theorem contDiffOn_homExt_evalPoly (d : ℕ) (P : MvPolynomial (Fin (d + 1)) ℝ) :
    ContDiffOn ℝ ∞
      (homExt (fun x : EuclideanSpace ℝ (Fin (d + 1)) => MvPolynomial.eval (fun i => x i) P))
      {0}ᶜ := by
  sorry

/-- Eigenvalue bridge: for a harmonic homogeneous polynomial `P` of degree `j`,
`Δ (homExt P) = -λ_j P` on `S^d`, `λ_j = j (j + d - 1)` (`main.tex` lines 327–329). -/
theorem laplacian_homExt_harmonicPoly (d j : ℕ) (P : MvPolynomial (Fin (d + 1)) ℝ)
    (hP : P.IsHomogeneous j)
    (hΔ : ∑ i, MvPolynomial.pderiv i (MvPolynomial.pderiv i P) = 0)
    (ξ : EuclideanSpace ℝ (Fin (d + 1))) (hξ : ξ ∈ sphere (0 : EuclideanSpace ℝ (Fin (d + 1))) 1) :
    Δ (homExt (fun x : EuclideanSpace ℝ (Fin (d + 1)) => MvPolynomial.eval (fun i => x i) P)) ξ
      = -(sphericalEigenvalue d j) * MvPolynomial.eval (fun i => ξ i) P := by
  sorry

/-- A homogeneous polynomial of degree `0` evaluates to a constant. -/
theorem evalPoly_homogeneous_zero_const (d : ℕ) (P : MvPolynomial (Fin (d + 1)) ℝ)
    (hP : P.IsHomogeneous 0) :
    ∃ c : ℝ, ∀ x : EuclideanSpace ℝ (Fin (d + 1)),
      MvPolynomial.eval (fun i => x i) P = c := by
  sorry

/-- A homogeneous polynomial of degree `1` evaluates to a linear form `ξ ↦ ⟪ξ, a⟫`. -/
theorem evalPoly_homogeneous_one_linear (d : ℕ) (Q : MvPolynomial (Fin (d + 1)) ℝ)
    (hQ : Q.IsHomogeneous 1) :
    ∃ a : EuclideanSpace ℝ (Fin (d + 1)), ∀ ξ : EuclideanSpace ℝ (Fin (d + 1)),
      MvPolynomial.eval (fun i => ξ i) Q = ⟪ξ, a⟫ := by
  sorry

end HarmonicMap
