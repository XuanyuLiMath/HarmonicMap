module

public import HarmonicMap.SixSphere.TestWedge

/-!
# The exterior square of the test function

`main.tex` lines 1408–1431 and 2055–2075: the exterior square of `a V + V_Z` with the link, bounded
below by the exterior mass of `V` with the even part, the reserve of the odd part, and the costs of
the cross term.
-/

open MeasureTheory Metric
open scoped RealInnerProductSpace

@[expose] public section

namespace HarmonicMap

/-- `ℝ^{n+1}`, the ambient space of `S^n`. -/
local notation "𝔼 " n:max => EuclideanSpace ℝ (Fin (n + 1))

variable {k : ℕ} {u : (𝔼 6) → 𝔼 k}

/-- `(a A + Z) / √s = a V + V_Z`. -/
theorem rotMap_eq_add (u : (𝔼 6) → 𝔼 k)
    (e : OrthonormalBasis (Fin 7) ℝ (EuclideanSpace ℝ (Fin 7))) (T : TestCoeffs)
    (v : EuclideanSpace ℝ (Fin 7)) :
    rotMap u e T v = T.a • normalizedHarmonic u v + corrMap u e T v := by
  have h : sourceDiag e (fun i => T.a + T.p i) v = T.a • v + sourceDiag e T.p v := by
    rw [← sourceDiag_const e T.a v]
    simp only [sourceDiag, sum_apply, smul_apply, ← Finset.sum_add_distrib, ← add_smul]
  rw [rotMap, corrMap, ContinuousLinearMap.comp_apply, ContinuousLinearMap.comp_apply, h, map_add,
    map_smul]

/-- The mass of the exterior product of `V` with a field, in terms of `v = A ξ`. -/
theorem integral_normalized_wedge {w : (𝔼 6) → 𝔼 k} (hs : 0 < firstHarmonicMass u) :
    ∫ ξ, (‖normalizedHarmonic u (ξ : 𝔼 6)‖ ^ 2 * ‖w ξ‖ ^ 2
        - ⟪normalizedHarmonic u (ξ : 𝔼 6), w ξ⟫ ^ 2) ∂(sphereMeasure (𝔼 6))
      = (∫ ξ, ‖bivector (w ξ) (firstHarmonic u (ξ : 𝔼 6))‖ ^ 2 ∂(sphereMeasure (𝔼 6)))
          / firstHarmonicMass u := by
  rw [← integral_div]
  refine integral_congr_ae (Filter.Eventually.of_forall fun ξ => ?_)
  simp only [normSq_bivector, normalizedHarmonic, smul_apply, norm_smul, real_inner_smul_left,
    mul_pow, norm_inv, Real.norm_eq_abs, inv_pow, sq_abs, Real.sq_sqrt hs.le,
    real_inner_comm (firstHarmonic u (ξ : 𝔼 6))]
  field_simp

/-- The exterior square of the test function (`main.tex` lines 2055–2075). -/
theorem test_wedge_ge (hu : IsSmoothLink 6 k u) (hs : 0 < firstHarmonicMass u)
    (e : OrthonormalBasis (Fin 7) ℝ (EuclideanSpace ℝ (Fin 7))) {T : TestCoeffs} (hr : 1 ≤ T.r)
    {cD cE : ℝ}
    (hcross : ∀ ξ ∈ sphere (0 : EuclideanSpace ℝ (Fin 7)) 1, ∀ y : 𝔼 k,
      10.5 * T.a * (T.r - 1) * (⟪normalizedHarmonic u ξ, y⟫ * ⟪corrMap u e T ξ, y⟫
          - ⟪normalizedHarmonic u ξ, corrMap u e T ξ⟫ * ‖y‖ ^ 2)
        ≤ cD * ⟪normalizedHarmonic u ξ, y⟫ ^ 2 + cE * ‖y‖ ^ 2) :
    6.25 * T.a ^ 2 * (T.r - 1) * evenWedgeMass u / firstHarmonicMass u
        + 5.25 * (T.r - 1) * oddReserve u e T - cD * evenContractionMass u
        - cE * ∫ ξ, ‖evenPart u ξ‖ ^ 2 ∂(sphereMeasure (𝔼 6))
      ≤ 5.25 * (T.r - 1) * (∫ ξ, (‖rotMap u e T (ξ : 𝔼 6)‖ ^ 2 - ⟪u ξ, rotMap u e T (ξ : 𝔼 6)⟫ ^ 2)
          ∂(sphereMeasure (𝔼 6)))
        + T.a ^ 2 * (T.r - 1) * wedgeMass u / firstHarmonicMass u := by
  have cu : Continuous fun ξ : sphere (0 : 𝔼 6) 1 => u ξ :=
    continuous_sphere_restrict hu.contDiffOn.continuousOn
  have cp := continuous_evenPart cu
  have cV : Continuous fun ξ : sphere (0 : 𝔼 6) 1 => normalizedHarmonic u ξ :=
    (normalizedHarmonic u).continuous.comp continuous_subtype_val
  have cR : Continuous fun ξ : sphere (0 : 𝔼 6) 1 => rotMap u e T ξ :=
    (rotMap u e T).continuous.comp continuous_subtype_val
  have h1 := integral_wedge_parity hu (rotMap u e T)
  have h2 : ∫ ξ, (‖rotMap u e T (ξ : 𝔼 6)‖ ^ 2 * ‖oddPart u ξ‖ ^ 2
      - ⟪rotMap u e T (ξ : 𝔼 6), oddPart u ξ⟫ ^ 2) ∂(sphereMeasure (𝔼 6)) = oddReserve u e T := rfl
  rw [h2] at h1
  have h3 := integral_normalized_wedge (u := u) (w := evenPart u) hs
  have h4 : ∫ ξ, ‖bivector (evenPart u ξ) (firstHarmonic u (ξ : 𝔼 6))‖ ^ 2 ∂(sphereMeasure (𝔼 6))
      = evenWedgeMass u := rfl
  rw [h4] at h3
  have i1 : Integrable (fun ξ : sphere (0 : 𝔼 6) 1 => ‖rotMap u e T ξ‖ ^ 2 * ‖evenPart u ξ‖ ^ 2
      - (⟪rotMap u e T ξ, evenPart u ξ⟫ : ℝ) ^ 2) (sphereMeasure (𝔼 6)) :=
    integrable_sphere_of_continuous 6 _
      (((cR.norm.pow 2).mul (cp.norm.pow 2)).sub ((cR.inner cp).pow 2))
  have i2 : Integrable (fun ξ : sphere (0 : 𝔼 6) 1 => ‖normalizedHarmonic u ξ‖ ^ 2
      * ‖evenPart u ξ‖ ^ 2 - (⟪normalizedHarmonic u ξ, evenPart u ξ⟫ : ℝ) ^ 2)
      (sphereMeasure (𝔼 6)) := integrable_sphere_of_continuous 6 _
    (((cV.norm.pow 2).mul (cp.norm.pow 2)).sub ((cV.inner cp).pow 2))
  have i3 : Integrable (fun ξ : sphere (0 : 𝔼 6) 1 =>
      (⟪normalizedHarmonic u (ξ : 𝔼 6), evenPart u ξ⟫ : ℝ) ^ 2) (sphereMeasure (𝔼 6)) :=
    integrable_sphere_of_continuous 6 _ ((cV.inner cp).pow 2)
  have i4 : Integrable (fun ξ : sphere (0 : 𝔼 6) 1 => ‖evenPart u ξ‖ ^ 2) (sphereMeasure (𝔼 6)) :=
    integrable_sphere_of_continuous 6 _ (cp.norm.pow 2)
  -- the pointwise inequality for the even part
  have h5 : 0 ≤ ∫ ξ, (5.25 * (T.r - 1) * (‖rotMap u e T (ξ : 𝔼 6)‖ ^ 2 * ‖evenPart u ξ‖ ^ 2
        - ⟪rotMap u e T (ξ : 𝔼 6), evenPart u ξ⟫ ^ 2)
      - 5.25 * (T.r - 1) * T.a ^ 2 * (‖normalizedHarmonic u (ξ : 𝔼 6)‖ ^ 2 * ‖evenPart u ξ‖ ^ 2
        - ⟪normalizedHarmonic u (ξ : 𝔼 6), evenPart u ξ⟫ ^ 2)
      + cD * ⟪normalizedHarmonic u (ξ : 𝔼 6), evenPart u ξ⟫ ^ 2 + cE * ‖evenPart u ξ‖ ^ 2)
      ∂(sphereMeasure (𝔼 6)) := by
    refine integral_nonneg fun ξ => ?_
    have h6 := hcross ξ ξ.2 (evenPart u ξ)
    have h7 : ‖rotMap u e T (ξ : 𝔼 6)‖ ^ 2 = T.a ^ 2 * ‖normalizedHarmonic u (ξ : 𝔼 6)‖ ^ 2
        + 2 * T.a * ⟪normalizedHarmonic u (ξ : 𝔼 6), corrMap u e T (ξ : 𝔼 6)⟫
        + ‖corrMap u e T (ξ : 𝔼 6)‖ ^ 2 := by
      rw [rotMap_eq_add, @norm_add_sq_real, norm_smul, mul_pow, Real.norm_eq_abs, sq_abs,
        real_inner_smul_left]
      ring
    have h8 : (⟪rotMap u e T (ξ : 𝔼 6), evenPart u ξ⟫ : ℝ)
        = T.a * ⟪normalizedHarmonic u (ξ : 𝔼 6), evenPart u ξ⟫
          + ⟪corrMap u e T (ξ : 𝔼 6), evenPart u ξ⟫ := by
      rw [rotMap_eq_add, inner_add_left, real_inner_smul_left]
    have h9 : 0 ≤ (T.r - 1) * (‖corrMap u e T (ξ : 𝔼 6)‖ ^ 2 * ‖evenPart u ξ‖ ^ 2
        - ⟪corrMap u e T (ξ : 𝔼 6), evenPart u ξ⟫ ^ 2) := by
      refine mul_nonneg (by linarith) (sub_nonneg.mpr ?_)
      have h := pow_le_pow_left₀ (abs_nonneg _)
        (abs_real_inner_le_norm (corrMap u e T (ξ : 𝔼 6)) (evenPart u ξ)) 2
      rwa [sq_abs, mul_pow] at h
    simp only [Pi.zero_apply]
    rw [h7, h8]
    linarith
  have j1 := i1.const_mul (5.25 * (T.r - 1))
  have j2 := i2.const_mul (5.25 * (T.r - 1) * T.a ^ 2)
  have j12 : Integrable (fun ξ : sphere (0 : 𝔼 6) 1 =>
      5.25 * (T.r - 1) * (‖rotMap u e T (ξ : 𝔼 6)‖ ^ 2 * ‖evenPart u ξ‖ ^ 2
        - ⟪rotMap u e T (ξ : 𝔼 6), evenPart u ξ⟫ ^ 2)
      - 5.25 * (T.r - 1) * T.a ^ 2 * (‖normalizedHarmonic u (ξ : 𝔼 6)‖ ^ 2 * ‖evenPart u ξ‖ ^ 2
        - ⟪normalizedHarmonic u (ξ : 𝔼 6), evenPart u ξ⟫ ^ 2)) (sphereMeasure (𝔼 6)) := j1.sub j2
  have j123 : Integrable (fun ξ : sphere (0 : 𝔼 6) 1 =>
      5.25 * (T.r - 1) * (‖rotMap u e T (ξ : 𝔼 6)‖ ^ 2 * ‖evenPart u ξ‖ ^ 2
        - ⟪rotMap u e T (ξ : 𝔼 6), evenPart u ξ⟫ ^ 2)
      - 5.25 * (T.r - 1) * T.a ^ 2 * (‖normalizedHarmonic u (ξ : 𝔼 6)‖ ^ 2 * ‖evenPart u ξ‖ ^ 2
        - ⟪normalizedHarmonic u (ξ : 𝔼 6), evenPart u ξ⟫ ^ 2)
      + cD * ⟪normalizedHarmonic u (ξ : 𝔼 6), evenPart u ξ⟫ ^ 2) (sphereMeasure (𝔼 6)) :=
    j12.add (i3.const_mul cD)
  rw [integral_add j123 (i4.const_mul cE), integral_add j12 (i3.const_mul cD), integral_sub j1 j2,
    integral_const_mul, integral_const_mul, integral_const_mul, integral_const_mul, h3] at h5
  have h10 : ∫ ξ, ⟪normalizedHarmonic u (ξ : 𝔼 6), evenPart u ξ⟫ ^ 2 ∂(sphereMeasure (𝔼 6))
      = evenContractionMass u := rfl
  rw [h10] at h5
  have h11 : 0 ≤ T.a ^ 2 * (T.r - 1) * (wedgeMass u - evenWedgeMass u) / firstHarmonicMass u :=
    div_nonneg (mul_nonneg (mul_nonneg (sq_nonneg _) (by linarith))
      (sub_nonneg.mpr (evenWedgeMass_le hu))) hs.le
  rw [h1]
  have h12 : 6.25 * T.a ^ 2 * (T.r - 1) * evenWedgeMass u / firstHarmonicMass u
      = 5.25 * (T.r - 1) * T.a ^ 2 * (evenWedgeMass u / firstHarmonicMass u)
        + T.a ^ 2 * (T.r - 1) * wedgeMass u / firstHarmonicMass u
        - T.a ^ 2 * (T.r - 1) * (wedgeMass u - evenWedgeMass u) / firstHarmonicMass u := by ring
  rw [h12]
  linarith

end HarmonicMap
