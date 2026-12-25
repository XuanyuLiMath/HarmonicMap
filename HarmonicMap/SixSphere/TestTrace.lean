module

public import HarmonicMap.SixSphere.TestRotation
public import HarmonicMap.Defs.ComparisonCore
public import HarmonicMap.SixSphere.NormalizedFrame

/-!
# The exact trace of a test

`main.tex` lines 1292–1296, 1408–1431 and 2313–2321. The trace of a test is expanded into the
reduced trace of its linear part, the forms that contain the mean, the constant `χ₀` and the linear
adjustment; the terms in `χ₀` are a complete square.
-/

open MeasureTheory Metric
open scoped ContDiff Laplacian RealInnerProductSpace

@[expose] public section

namespace HarmonicMap

/-- `ℝ^{n+1}`, the ambient space of `S^n`. -/
local notation "𝔼 " n:max => EuclideanSpace ℝ (Fin (n + 1))

variable {k : ℕ} {u : (𝔼 6) → 𝔼 k}

/-- The full expansion of the test trace into the eleven forms (`main.tex` lines 1292–1296
and 2313–2321). Here `La = rotMap u e T`, `Lb = testMatrix u e T`, `f ξ = ⟨V ξ, ū⟩` and
`χ = χ₀`. -/
theorem testTrace_expand (hu : IsSmoothLink 6 k u)
    (hharm : IsHarmonicMapOn (homExt u) (sphere 0 1))
    (e : OrthonormalBasis (Fin 7) ℝ (𝔼 6)) (x : Fin 7 → ℝ) (T : TestCoeffs) :
    testTrace u e x T
      = reducedTrace (d := 6) T.r (hShift 6) u (fun ζ => rotMap u e T ζ) (testMatrix u e T)
        + T.c ^ 2 / firstHarmonicMass u * (6.25 * (‖sphereAverage u‖ ^ 2
            + (T.r - 1) * ∫ ξ, ⟪u ξ, sphereAverage u⟫ ^ 2 ∂(sphereMeasure (𝔼 6))))
        + 2 * (T.c / √(firstHarmonicMass u)) * (6.25 * ((T.r - 1)
            * ∫ ξ, ⟪u ξ, sphereAverage u⟫ * ⟪u ξ, rotMap u e T ξ⟫ ∂(sphereMeasure (𝔼 6))))
        + (T.χ₀ (sixScalars u x)) ^ 2 * (6.25 * T.r - (T.r - 2) * linkEnergy u)
        - 2 * (T.χ₀ (sixScalars u x)) * ((12 + 0.25 * T.r) / 7
              * (∑ i, ⟪firstHarmonic u (e i), rotMap u e T (e i)⟫)
            + 13.5 / 7 * (∑ i, ⟪firstHarmonic u (e i), testMatrix u e T (e i)⟫)
            + T.c / √(firstHarmonicMass u) * (6.25 * T.r * ‖sphereAverage u‖ ^ 2))
        + T.ℓ ^ 2 * (12.25 * T.r * (∫ ξ, ⟪normalizedHarmonic u ξ, sphereAverage u⟫ ^ 2
              ∂(sphereMeasure (𝔼 6)))
            - (T.r - 2) * ∫ ξ, gradNormSq (homExt u) ξ
              * ⟪normalizedHarmonic u ξ, sphereAverage u⟫ ^ 2 ∂(sphereMeasure (𝔼 6)))
        - 2 * T.ℓ * (12.25 * T.r * (∫ ξ, ⟪normalizedHarmonic u ξ, sphereAverage u⟫
              * ⟪u ξ, rotMap u e T ξ⟫ ∂(sphereMeasure (𝔼 6)))
            - 14 * (T.r - 1) * (∫ ξ, ⟪normalizedHarmonic u ξ, sphereAverage u⟫
              * ⟪u ξ - sphereAverage u, rotMap u e T ξ⟫ ∂(sphereMeasure (𝔼 6)))
            + 15.75 * ∫ ξ, ⟪normalizedHarmonic u ξ, sphereAverage u⟫
              * ⟪u ξ - sphereAverage u, testMatrix u e T ξ⟫ ∂(sphereMeasure (𝔼 6)))
        - 2 * T.ℓ * (T.c / √(firstHarmonicMass u)) * (6.25 * T.r
            * ∫ ξ, ⟪normalizedHarmonic u ξ, sphereAverage u⟫ * ⟪u ξ, sphereAverage u⟫
              ∂(sphereMeasure (𝔼 6))) := by
  set s := firstHarmonicMass u with hs
  set ū := sphereAverage u with hū
  set V := normalizedHarmonic u with hV
  set La := rotMap u e T with hLa
  set Lb := testMatrix u e T with hLb
  set χ := T.χ₀ (sixScalars u x) with hχ
  set g0 := V.adjoint ū with hg0
  set c0 := T.c / √s with hc0
  have hsnn : (0 : ℝ) ≤ s := by
    rw [hs, firstHarmonicMass]
    exact integral_nonneg fun ξ => sq_nonneg _
  have hsq : c0 ^ 2 = T.c ^ 2 / s := by rw [hc0, div_pow, Real.sq_sqrt hsnn]
  -- the smooth fields of the four-term decomposition
  have hU := hu.contDiffOn
  have hρc : ContDiffOn ℝ ∞ (homExt fun ζ : 𝔼 6 => (⟪ζ, g0⟫ : ℝ)) {0}ᶜ :=
    contDiffOn_homExt_inner_left g0
  have hLaC : ContDiffOn ℝ ∞ (homExt fun ξ => La ξ) {0}ᶜ := contDiffOn_homExt_clm La
  have hF2 : ContDiffOn ℝ ∞ (homExt fun ξ => La ξ + c0 • ū) {0}ᶜ := hLaC.add contDiffOn_const
  have hF1 : ContDiffOn ℝ ∞ (homExt fun ξ => (La ξ + c0 • ū) + (-χ) • u ξ) {0}ᶜ :=
    hF2.add (hU.const_smul (-χ))
  have hfu : ContDiffOn ℝ ∞ (homExt fun ζ => (⟪ζ, g0⟫ : ℝ) • u ζ) {0}ᶜ := hρc.smul hU
  have hconst : ContDiffOn ℝ ∞ (homExt fun _ : 𝔼 6 => ū) {0}ᶜ := contDiffOn_const
  -- `testField` as the nested sum, `testMatrix` as the nested sum with zero matrices
  have htf : testField u e x T
      = fun ξ => ((La ξ + c0 • ū) + (-χ) • u ξ) + (-T.ℓ) • ((⟪ξ, g0⟫ : ℝ) • u ξ) := by
    funext ξ
    have hLaξ : La ξ = normalizedHarmonic u ((sourceDiag e fun i => T.a + T.p i) ξ) := by
      rw [hLa, rotMap, ContinuousLinearMap.comp_apply]
    have hadj : (⟪(ξ : 𝔼 6), g0⟫ : ℝ) = ⟪V ξ, ū⟫ := by
      rw [hg0, ContinuousLinearMap.adjoint_inner_right]
    rw [testField, ← hLaξ]
    simp only [← hs, ← hū, ← hV, ← hχ, ← hc0]
    rw [← hadj]
    module
  have htm : Lb = ((Lb + c0 • (0 : (𝔼 6) →L[ℝ] 𝔼 k)) + (-χ) • 0) + (-T.ℓ) • 0 := by
    module
  rw [testTrace, ← hLb, htf]
  conv_lhs => rw [htm]
  -- Peel the three outer scalars with `reducedTrace_add_smul`.
  rw [reducedTrace_add_smul hU T.r (hShift 6) (-T.ℓ) hF1 hfu
      ((Lb + c0 • 0) + (-χ) • 0) 0,
    reducedTrace_add_smul hU T.r (hShift 6) (-χ) hF2 hU (Lb + c0 • 0) 0,
    reducedTrace_add_smul hU T.r (hShift 6) c0 hLaC hconst Lb 0,
    reducedBilin_add_smul_left hU T.r (hShift 6) (-χ) hF2 hU hfu (Lb + c0 • 0) 0 0,
    reducedBilin_add_smul_left hU T.r (hShift 6) c0 hLaC hconst hfu Lb 0 0,
    reducedBilin_add_smul_left hU T.r (hShift 6) c0 hLaC hconst hU Lb 0 0]
  -- Substitute the computed forms.
  obtain ⟨hC1, hC2, hC3⟩ := reducedBilin_average_r hu hharm T.r Lb
  obtain ⟨hA1, hA2⟩ := reducedBilin_inner_smul_self hu hharm T.r g0
  have hself := reducedTrace_self hu hharm T.r (hShift 6)
  have harr := (arrayForms_six hu hharm T.r La Lb e).1
  have hT5b := reducedBilin_clm_inner_smul hu hharm T.r g0 La Lb
  have hT5c := reducedTrace_inner_smul hu hharm T.r g0
  -- `reducedBilin (rotMap) Lb (const ū) 0 = comm → reducedBilin (const ū) 0 (rotMap) Lb`
  rw [reducedBilin_comm T.r (hShift 6) u (fun ξ => La ξ) (fun _ => ū) Lb 0,
    reducedBilin_comm T.r (hShift 6) u (fun ξ => La ξ) u Lb 0,
    hC3 La, hC2, (reducedBilin_average_r hu hharm T.r 0).1, hself,
    harr, hA1, hA2, hT5b, hT5c]
  -- convert `⟨ξ, g0⟩` to `⟨V ξ, ū⟩`
  have c1 : ∫ ξ, ⟪(ξ : 𝔼 6), g0⟫ * ⟪u ξ, La ξ⟫ ∂(sphereMeasure (𝔼 6))
      = ∫ ξ, ⟪V ξ, ū⟫ * ⟪u ξ, La ξ⟫ ∂(sphereMeasure (𝔼 6)) :=
    integral_congr_ae (Filter.Eventually.of_forall fun ξ => by
      simp only [hg0, ContinuousLinearMap.adjoint_inner_right])
  have c2 : ∫ ξ, ⟪(ξ : 𝔼 6), g0⟫ * ⟪u ξ - ū, La ξ⟫ ∂(sphereMeasure (𝔼 6))
      = ∫ ξ, ⟪V ξ, ū⟫ * ⟪u ξ - ū, La ξ⟫ ∂(sphereMeasure (𝔼 6)) :=
    integral_congr_ae (Filter.Eventually.of_forall fun ξ => by
      simp only [hg0, ContinuousLinearMap.adjoint_inner_right])
  have c3 : ∫ ξ, ⟪(ξ : 𝔼 6), g0⟫ * ⟪u ξ - ū, Lb ξ⟫ ∂(sphereMeasure (𝔼 6))
      = ∫ ξ, ⟪V ξ, ū⟫ * ⟪u ξ - ū, Lb ξ⟫ ∂(sphereMeasure (𝔼 6)) :=
    integral_congr_ae (Filter.Eventually.of_forall fun ξ => by
      simp only [hg0, ContinuousLinearMap.adjoint_inner_right])
  have c4 : ∫ ξ, ⟪(ξ : 𝔼 6), g0⟫ * ⟪u ξ, ū⟫ ∂(sphereMeasure (𝔼 6))
      = ∫ ξ, ⟪V ξ, ū⟫ * ⟪u ξ, ū⟫ ∂(sphereMeasure (𝔼 6)) :=
    integral_congr_ae (Filter.Eventually.of_forall fun ξ => by
      simp only [hg0, ContinuousLinearMap.adjoint_inner_right])
  have c5 : ∫ ξ, ⟪(ξ : 𝔼 6), g0⟫ ^ 2 ∂(sphereMeasure (𝔼 6))
      = ∫ ξ, ⟪V ξ, ū⟫ ^ 2 ∂(sphereMeasure (𝔼 6)) :=
    integral_congr_ae (Filter.Eventually.of_forall fun ξ => by
      simp only [hg0, ContinuousLinearMap.adjoint_inner_right])
  have c6 : ∫ ξ, gradNormSq (homExt u) ξ * ⟪(ξ : 𝔼 6), g0⟫ ^ 2 ∂(sphereMeasure (𝔼 6))
      = ∫ ξ, gradNormSq (homExt u) ξ * ⟪V ξ, ū⟫ ^ 2 ∂(sphereMeasure (𝔼 6)) :=
    integral_congr_ae (Filter.Eventually.of_forall fun ξ => by
      simp only [hg0, ContinuousLinearMap.adjoint_inner_right])
  rw [c1, c2, c3, c4, c5, c6, hsq, show hShift 6 = (25 : ℝ) / 4 from by norm_num [hShift]]
  push_cast
  ring

/-- The two terms of the test trace in `χ₀` combine to the completed square
`-(C₁ s + P_c c B)² / (D_p t · s)` when `a + b = 1` and `∑ x_i p_i = 0` (`main.tex` line 1423). -/
theorem testTrace_chi_eq
    {e : OrthonormalBasis (Fin 7) ℝ (𝔼 6)} {x : Fin 7 → ℝ} (hF : IsSingularFrame u e x)
    (hs : 0 < firstHarmonicMass u) (T : TestCoeffs) (hab : T.a + T.b = 1)
    (hp : ∑ i, x i * T.p i = 0) (hDp : T.Dp (linkEnergy u - 6) ≠ 0) :
    (T.χ₀ (sixScalars u x)) ^ 2 * (6.25 * T.r - (T.r - 2) * linkEnergy u)
        - 2 * (T.χ₀ (sixScalars u x)) * ((12 + 0.25 * T.r) / 7
              * (∑ i, ⟪firstHarmonic u (e i), rotMap u e T (e i)⟫)
            + 13.5 / 7 * (∑ i, ⟪firstHarmonic u (e i), testMatrix u e T (e i)⟫)
            + T.c / √(firstHarmonicMass u) * (6.25 * T.r * ‖sphereAverage u‖ ^ 2))
      = -(T.C₁ * firstHarmonicMass u + T.Pc * T.c * ‖sphereAverage u‖ ^ 2) ^ 2
          / (T.Dp (linkEnergy u - 6) * firstHarmonicMass u) := by
  set s := firstHarmonicMass u with hsdef
  obtain ⟨_, _, hsum⟩ := normalized_frame hF hs
  have hsqs : √s * √s = s := Real.mul_self_sqrt hs.le
  have hsq0 : √s ≠ 0 := Real.sqrt_ne_zero'.mpr hs
  have hinvs : (√s)⁻¹ * s = √s := by rw [inv_mul_eq_div, Real.div_sqrt]
  -- `⟨A e_i, V e_i⟩ = √s x_i`
  have hAV : ∀ i, ⟪firstHarmonic u (e i), normalizedHarmonic u (e i)⟫ = √s * x i := fun i => by
    rw [normalizedHarmonic, smul_apply, real_inner_smul_right, hF.inner_firstHarmonic i i,
      ite_eq_left rfl]
    simp only [← hsdef]
    rw [← mul_assoc, hinvs]
  -- the two column sums
  have hcolLa : ∑ i, ⟪firstHarmonic u (e i), rotMap u e T (e i)⟫ = √s * (7 * T.a) := by
    have col : ∀ i, ⟪firstHarmonic u (e i), rotMap u e T (e i)⟫
        = √s * T.a * x i + √s * (x i * T.p i) := fun i => by
      rw [rotMap, ContinuousLinearMap.comp_apply, sourceDiag_apply_basis, map_smul,
        real_inner_smul_right, hAV]; ring
    rw [Finset.sum_congr rfl fun i _ => col i, Finset.sum_add_distrib, ← Finset.mul_sum,
      ← Finset.mul_sum, hsum, hp]
    ring
  have hcolLb : ∑ i, ⟪firstHarmonic u (e i), testMatrix u e T (e i)⟫ = √s * (7 * T.b) := by
    have col : ∀ i, ⟪firstHarmonic u (e i), testMatrix u e T (e i)⟫
        = √s * T.b * x i + √s * T.kZ * (x i * T.p i) := fun i => by
      rw [testMatrix, ContinuousLinearMap.comp_apply, sourceDiag_apply_basis, map_smul,
        real_inner_smul_right, hAV]; ring
    rw [Finset.sum_congr rfl fun i _ => col i, Finset.sum_add_distrib, ← Finset.mul_sum,
      ← Finset.mul_sum, hsum, hp]
    ring
  have hDpeq : (6.25 : ℝ) * T.r - (T.r - 2) * linkEnergy u = T.Dp (linkEnergy u - 6) := by
    rw [TestCoeffs.Dp, TestCoeffs.Dc]; ring
  rw [hcolLa, hcolLb, hDpeq, TestCoeffs.χ₀]
  simp only [sixScalars, ← hsdef, TestCoeffs.C₁, TestCoeffs.Pc]
  rw [show T.b = 1 - T.a from by linarith]
  obtain ⟨rt, hrt⟩ : ∃ rt, √s = rt := ⟨_, rfl⟩
  have hrt0 : rt ≠ 0 := hrt ▸ hsq0
  have hs2 : s = rt ^ 2 := by rw [← hrt, Real.sq_sqrt hs.le]
  rw [hrt, hs2]
  field_simp
  ring

end HarmonicMap
