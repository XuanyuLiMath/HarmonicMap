module

public import HarmonicMap.SixSphere.TestTrace
public import HarmonicMap.SixSphere.TestGain
public import HarmonicMap.SixSphere.CoreTrace
public import HarmonicMap.SixSphere.ExteriorIdentities

/-!
# The trace of a test as a comparison

`main.tex` lines 1404–1535 and 2040–2120. The exact trace of a test with a diagonal correction, the
identities (E.D), and the estimates for the mean, for the exterior square and for the correction
give a lower bound for minus the trace in terms of the scalars of the link.
-/

open MeasureTheory Metric
open scoped RealInnerProductSpace

@[expose] public section

namespace HarmonicMap

/-- `ℝ^{n+1}`, the ambient space of `S^n`. -/
local notation "𝔼 " n:max => EuclideanSpace ℝ (Fin (n + 1))

variable {k : ℕ} {u : (𝔼 6) → 𝔼 k} {e : OrthonormalBasis (Fin 7) ℝ (EuclideanSpace ℝ (Fin 7))}
  {x : Fin 7 → ℝ}

/-- The pairings of a function with the linear part of a test. -/
theorem integral_mul_test_linear {g : sphere (0 : 𝔼 6) 1 → ℝ}
    (hg : Continuous g) {w : (𝔼 6) → 𝔼 k} (hw : Continuous fun ξ : sphere (0 : 𝔼 6) 1 => w ξ)
    (e : OrthonormalBasis (Fin 7) ℝ (EuclideanSpace ℝ (Fin 7))) (T : TestCoeffs) :
    (∫ ξ, g ξ * ⟪w ξ, rotMap u e T (ξ : 𝔼 6)⟫ ∂(sphereMeasure (𝔼 6))
        = T.a * (∫ ξ, g ξ * ⟪w ξ, normalizedHarmonic u (ξ : 𝔼 6)⟫ ∂(sphereMeasure (𝔼 6)))
          + ∫ ξ, g ξ * ⟪w ξ, corrMap u e T (ξ : 𝔼 6)⟫ ∂(sphereMeasure (𝔼 6))) ∧
      ∫ ξ, g ξ * ⟪w ξ, testMatrix u e T (ξ : 𝔼 6)⟫ ∂(sphereMeasure (𝔼 6))
        = T.b * (∫ ξ, g ξ * ⟪w ξ, normalizedHarmonic u (ξ : 𝔼 6)⟫ ∂(sphereMeasure (𝔼 6)))
          + T.kZ * ∫ ξ, g ξ * ⟪w ξ, corrMap u e T (ξ : 𝔼 6)⟫ ∂(sphereMeasure (𝔼 6)) := by
  have cV : Continuous fun ξ : sphere (0 : 𝔼 6) 1 => normalizedHarmonic u ξ :=
    (normalizedHarmonic u).continuous.comp continuous_subtype_val
  have cZ : Continuous fun ξ : sphere (0 : 𝔼 6) 1 => corrMap u e T ξ :=
    (corrMap u e T).continuous.comp continuous_subtype_val
  have i1 : ∀ c : ℝ, Integrable (fun ξ : sphere (0 : 𝔼 6) 1 =>
      c * (g ξ * (⟪w ξ, normalizedHarmonic u (ξ : 𝔼 6)⟫ : ℝ))) (sphereMeasure (𝔼 6)) := fun c =>
    integrable_sphere_of_continuous 6 _ (continuous_const.mul (hg.mul (hw.inner cV)))
  have i2 : ∀ c : ℝ, Integrable (fun ξ : sphere (0 : 𝔼 6) 1 =>
      c * (g ξ * (⟪w ξ, corrMap u e T (ξ : 𝔼 6)⟫ : ℝ))) (sphereMeasure (𝔼 6)) := fun c =>
    integrable_sphere_of_continuous 6 _ (continuous_const.mul (hg.mul (hw.inner cZ)))
  constructor
  · have h : (fun ξ : sphere (0 : 𝔼 6) 1 => g ξ * (⟪w ξ, rotMap u e T (ξ : 𝔼 6)⟫ : ℝ))
        = fun ξ : sphere (0 : 𝔼 6) 1 => T.a * (g ξ * ⟪w ξ, normalizedHarmonic u (ξ : 𝔼 6)⟫)
          + 1 * (g ξ * ⟪w ξ, corrMap u e T (ξ : 𝔼 6)⟫) := by
      funext ξ
      rw [rotMap_eq_add, inner_add_right, real_inner_smul_right]
      ring
    rw [h, integral_add (i1 _) (i2 _), integral_const_mul, integral_const_mul, one_mul]
  · have h : (fun ξ : sphere (0 : 𝔼 6) 1 => g ξ * (⟪w ξ, testMatrix u e T (ξ : 𝔼 6)⟫ : ℝ))
        = fun ξ : sphere (0 : 𝔼 6) 1 => T.b * (g ξ * ⟪w ξ, normalizedHarmonic u (ξ : 𝔼 6)⟫)
          + T.kZ * (g ξ * ⟪w ξ, corrMap u e T (ξ : 𝔼 6)⟫) := by
      funext ξ
      rw [testMatrix_eq_add, add_apply, smul_apply, smul_apply, inner_add_right,
        real_inner_smul_right, real_inner_smul_right]
      ring
    rw [h, integral_add (i1 _) (i2 _), integral_const_mul, integral_const_mul]

/-- The trace of a test in terms of the pairings with `V` and with the correction `V_Z`. -/
theorem testTrace_eq_pairings (hu : IsSmoothLink 6 k u)
    (hharm : IsHarmonicMapOn (homExt u) (sphere 0 1)) (hF : IsSingularFrame u e x)
    (hs : 0 < firstHarmonicMass u) (T : TestCoeffs) (hab : T.a + T.b = 1)
    (hp : ∑ i, x i * T.p i = 0) (hD : T.Dp (linkEnergy u - 6) ≠ 0) :
    testTrace u e x T
      = reducedTrace (d := 6) T.r (hShift 6) u (fun ζ => rotMap u e T ζ) (testMatrix u e T)
        + T.c ^ 2 / firstHarmonicMass u * (6.25 * (‖sphereAverage u‖ ^ 2
            + (T.r - 1) * ∫ ξ, ⟪u ξ, sphereAverage u⟫ ^ 2 ∂(sphereMeasure (𝔼 6))))
        + 2 * T.c * (6.25 * ((T.r - 1) * (T.a * ((∫ ξ, ⟪u ξ, sphereAverage u⟫
              * ⟪u ξ, normalizedHarmonic u (ξ : 𝔼 6)⟫ ∂(sphereMeasure (𝔼 6)))
                / √(firstHarmonicMass u))
            + (∫ ξ, ⟪u ξ, sphereAverage u⟫ * ⟪u ξ, corrMap u e T (ξ : 𝔼 6)⟫
              ∂(sphereMeasure (𝔼 6))) / √(firstHarmonicMass u))))
        - (T.C₁ * firstHarmonicMass u + T.Pc * T.c * ‖sphereAverage u‖ ^ 2) ^ 2
            / (T.Dp (linkEnergy u - 6) * firstHarmonicMass u)
        + T.ℓ ^ 2 * (12.25 * T.r * (∫ ξ, ⟪normalizedHarmonic u (ξ : 𝔼 6), sphereAverage u⟫ ^ 2
              ∂(sphereMeasure (𝔼 6)))
            - (T.r - 2) * ∫ ξ, gradNormSq (homExt u) ξ
              * ⟪normalizedHarmonic u (ξ : 𝔼 6), sphereAverage u⟫ ^ 2 ∂(sphereMeasure (𝔼 6)))
        - 2 * T.ℓ * (12.25 * T.r
            * (T.a * ((∫ ξ, ⟪normalizedHarmonic u (ξ : 𝔼 6), sphereAverage u⟫ ^ 2
                ∂(sphereMeasure (𝔼 6)))
              + ∫ ξ, ⟪normalizedHarmonic u (ξ : 𝔼 6), sphereAverage u⟫
                * ⟪u ξ - sphereAverage u, normalizedHarmonic u (ξ : 𝔼 6)⟫ ∂(sphereMeasure (𝔼 6)))
              + ((∫ ξ, ⟪normalizedHarmonic u (ξ : 𝔼 6), sphereAverage u⟫
                * ⟪sphereAverage u, corrMap u e T (ξ : 𝔼 6)⟫ ∂(sphereMeasure (𝔼 6)))
              + ∫ ξ, ⟪normalizedHarmonic u (ξ : 𝔼 6), sphereAverage u⟫
                * ⟪u ξ - sphereAverage u, corrMap u e T (ξ : 𝔼 6)⟫ ∂(sphereMeasure (𝔼 6))))
            - 14 * (T.r - 1)
              * (T.a * (∫ ξ, ⟪normalizedHarmonic u (ξ : 𝔼 6), sphereAverage u⟫
                * ⟪u ξ - sphereAverage u, normalizedHarmonic u (ξ : 𝔼 6)⟫ ∂(sphereMeasure (𝔼 6)))
              + ∫ ξ, ⟪normalizedHarmonic u (ξ : 𝔼 6), sphereAverage u⟫
                * ⟪u ξ - sphereAverage u, corrMap u e T (ξ : 𝔼 6)⟫ ∂(sphereMeasure (𝔼 6)))
            + 15.75 * (T.b * (∫ ξ, ⟪normalizedHarmonic u (ξ : 𝔼 6), sphereAverage u⟫
                * ⟪u ξ - sphereAverage u, normalizedHarmonic u (ξ : 𝔼 6)⟫ ∂(sphereMeasure (𝔼 6)))
              + T.kZ * ∫ ξ, ⟪normalizedHarmonic u (ξ : 𝔼 6), sphereAverage u⟫
                * ⟪u ξ - sphereAverage u, corrMap u e T (ξ : 𝔼 6)⟫ ∂(sphereMeasure (𝔼 6)))
            + T.c * T.Pc * ∫ ξ, ⟪normalizedHarmonic u (ξ : 𝔼 6), sphereAverage u⟫ ^ 2
                ∂(sphereMeasure (𝔼 6))) := by
  have hq : √(firstHarmonicMass u) ≠ 0 := (Real.sqrt_pos.mpr hs).ne'
  have cu : Continuous fun ξ : sphere (0 : 𝔼 6) 1 => u ξ :=
    continuous_sphere_restrict hu.contDiffOn.continuousOn
  have cV : Continuous fun ξ : sphere (0 : 𝔼 6) 1 => normalizedHarmonic u ξ :=
    (normalizedHarmonic u).continuous.comp continuous_subtype_val
  have cZ : Continuous fun ξ : sphere (0 : 𝔼 6) 1 => corrMap u e T ξ :=
    (corrMap u e T).continuous.comp continuous_subtype_val
  have cf : Continuous fun ξ : sphere (0 : 𝔼 6) 1 =>
      (⟪normalizedHarmonic u (ξ : 𝔼 6), sphereAverage u⟫ : ℝ) := cV.inner continuous_const
  have h1 := testTrace_expand hu hharm e x T
  have h2 := testTrace_chi_eq hF hs T hab hp hD
  have a1 := (integral_mul_test_linear (u := u) (g := fun ξ => (⟪u ξ, sphereAverage u⟫ : ℝ))
    (cu.inner continuous_const) cu e T).1
  have a2 := (integral_mul_test_linear (u := u)
    (g := fun ξ => (⟪normalizedHarmonic u (ξ : 𝔼 6), sphereAverage u⟫ : ℝ)) cf cu e T).1
  have a3 := integral_mul_test_linear (u := u)
    (g := fun ξ => (⟪normalizedHarmonic u (ξ : 𝔼 6), sphereAverage u⟫ : ℝ)) cf
    (w := fun ξ => u ξ - sphereAverage u) (cu.sub continuous_const) e T
  -- the part of `u` that is the mean
  have split : ∀ W : (𝔼 6) →L[ℝ] 𝔼 k,
      ∫ ξ, ⟪normalizedHarmonic u (ξ : 𝔼 6), sphereAverage u⟫ * ⟪u ξ, W (ξ : 𝔼 6)⟫
          ∂(sphereMeasure (𝔼 6))
        = (∫ ξ, ⟪normalizedHarmonic u (ξ : 𝔼 6), sphereAverage u⟫
            * ⟪sphereAverage u, W (ξ : 𝔼 6)⟫ ∂(sphereMeasure (𝔼 6)))
          + ∫ ξ, ⟪normalizedHarmonic u (ξ : 𝔼 6), sphereAverage u⟫
            * ⟪u ξ - sphereAverage u, W (ξ : 𝔼 6)⟫ ∂(sphereMeasure (𝔼 6)) := fun W => by
    have cW : Continuous fun ξ : sphere (0 : 𝔼 6) 1 => W ξ :=
      W.continuous.comp continuous_subtype_val
    have j1 : Integrable (fun ξ : sphere (0 : 𝔼 6) 1 =>
        (⟪normalizedHarmonic u (ξ : 𝔼 6), sphereAverage u⟫ * ⟪sphereAverage u, W (ξ : 𝔼 6)⟫ : ℝ))
        (sphereMeasure (𝔼 6)) :=
      integrable_sphere_of_continuous 6 _ (cf.mul (continuous_const.inner cW))
    have j2 : Integrable (fun ξ : sphere (0 : 𝔼 6) 1 =>
        (⟪normalizedHarmonic u (ξ : 𝔼 6), sphereAverage u⟫
          * ⟪u ξ - sphereAverage u, W (ξ : 𝔼 6)⟫ : ℝ)) (sphereMeasure (𝔼 6)) :=
      integrable_sphere_of_continuous 6 _ (cf.mul ((cu.sub continuous_const).inner cW))
    rw [← integral_add j1 j2]
    refine integral_congr_ae (Filter.Eventually.of_forall fun ξ => ?_)
    simp only [inner_sub_left]
    ring
  have a4 := split (normalizedHarmonic u)
  have a5 := split (corrMap u e T)
  have a6 : ∫ ξ, ⟪normalizedHarmonic u (ξ : 𝔼 6), sphereAverage u⟫
      * ⟪sphereAverage u, normalizedHarmonic u (ξ : 𝔼 6)⟫ ∂(sphereMeasure (𝔼 6))
      = ∫ ξ, ⟪normalizedHarmonic u (ξ : 𝔼 6), sphereAverage u⟫ ^ 2 ∂(sphereMeasure (𝔼 6)) := by
    refine integral_congr_ae (Filter.Eventually.of_forall fun ξ => ?_)
    simp only [real_inner_comm (normalizedHarmonic u (ξ : 𝔼 6)), pow_two]
  have a7 := (integral_sq_link_le hu hs (sphereAverage u)).2
  rw [a4, a5, a6] at a2
  rw [a1, a2, a3.1, a3.2, a7] at h1
  rw [h1]
  have h3 : T.c / √(firstHarmonicMass u) * √(firstHarmonicMass u) = T.c := div_mul_cancel₀ _ hq
  have h4 : T.Pc = 6.25 * T.r := rfl
  clear h1 a1 a2 a3 a4 a5 a6 a7 split
  generalize (∫ ξ, ⟪normalizedHarmonic u (ξ : 𝔼 6), sphereAverage u⟫ ^ 2
    ∂(sphereMeasure (𝔼 6))) = F at *
  generalize (∫ ξ, ⟪u ξ, sphereAverage u⟫ * ⟪u ξ, normalizedHarmonic u (ξ : 𝔼 6)⟫
    ∂(sphereMeasure (𝔼 6))) = I₁ at *
  generalize (∫ ξ, ⟪u ξ, sphereAverage u⟫ * ⟪u ξ, corrMap u e T (ξ : 𝔼 6)⟫
    ∂(sphereMeasure (𝔼 6))) = I₂ at *
  linear_combination h2 - (2 * T.ℓ * (6.25 * T.r) * F) * h3 + (2 * T.ℓ * T.c * F) * h4

/-- The lower bound for minus the trace of a test with a diagonal correction (`main.tex` lines
1404–1535 and 2040–2120). -/
theorem test_trace_le (hu : IsSmoothLink 6 k u) (hharm : IsHarmonicMapOn (homExt u) (sphere 0 1))
    (hF : IsSingularFrame u e x) (hs : 0 < firstHarmonicMass u) (ht : 6 < linkEnergy u)
    {T : TestCoeffs} (hr : 2 ≤ T.r) (ha : 0 ≤ T.a) (hab : T.a + T.b = 1)
    (hD : T.Dp (linkEnergy u - 6) ≠ 0) {η cD cE Df ρ₀ ρ₁ : ℝ} (hη : 0 ≤ η)
    (hdiag : ∀ i, x i * T.p i = η * (1 - x i))
    (hmix : η * (4.5 * (T.a * T.kZ + T.b) - 2 * T.a * (T.r - 1)) = 0)
    (hcross : ∀ ξ ∈ sphere (0 : EuclideanSpace ℝ (Fin 7)) 1, ∀ y : 𝔼 k,
      10.5 * T.a * (T.r - 1) * (⟪normalizedHarmonic u ξ, y⟫ * ⟪corrMap u e T ξ, y⟫
          - ⟪normalizedHarmonic u ξ, corrMap u e T ξ⟫ * ‖y‖ ^ 2)
        ≤ cD * ⟪normalizedHarmonic u ξ, y⟫ ^ 2 + cE * ‖y‖ ^ 2)
    (hDf : IsLinearBound u T.r Df)
    (hrec : ρ₀ + ρ₁ * (1 - 18 * ((sixHarmonics u x).w / (sixHarmonics u x).z))
      ≤ 1 / (1 + (sixHarmonics u x).w - T.τ * (sixHarmonics u x).z)) :
    (linkEnergy u - 6) * ((T.α * ρ₀ - T.Ds / (sixHarmonics u x).z - T.L / 18 - 3.5 * T.b₂
            - 0.8 * T.A' * (1 + 2 * (sixHarmonics u x).z / 27))
          - (4.2 * T.A' + T.T₀ * (1 + (sixHarmonics u x).z / 18)) * (sixHarmonics u x).m
          + ((T.L + 0.8 * T.A' * (sixHarmonics u x).z + 4.8 * T.A' * ((sixHarmonics u x).w
              + (sixHarmonics u x).z / 18) + T.T₀ * spread x) / 18 + T.α * ρ₁)
            * (1 - 18 * ((sixHarmonics u x).w / (sixHarmonics u x).z))
          + T.T₀ * (sixHarmonics u x).deltaPhi)
        + T.A' * (31.25 * evenWedgeMass u + 0.8 * currentDefect u) / firstHarmonicMass u
        + T.h₀ * wedgeDefect u / firstHarmonicMass u
        + (5.25 * (T.r - 1) * oddReserve u e T - cD * evenContractionMass u
          - cE * (∫ ξ, ‖evenPart u ξ‖ ^ 2 ∂(sphereMeasure (𝔼 6))) - diagSquare u e x T)
        + (linkEnergy u - 6) * η * (5 * T.ρ * (sixHarmonics u x).kE + 2 * T.a * (T.r - 1)
            * ((sixHarmonics u x).m
              - (1 - x 6) * ((sixHarmonics u x).w / (sixHarmonics u x).z)))
        + ‖sphereAverage u‖ ^ 2 * (2 * T.c * (T.Pc * T.C₁ / T.Dp (linkEnergy u - 6))
            - 6.25 * T.c ^ 2 * (1 + T.r * (sixHarmonics u x).w)
            + T.Pc ^ 2 * T.c ^ 2 * (sixHarmonics u x).z * (sixHarmonics u x).eStar
              / T.Dp (linkEnergy u - 6))
        - T.Yc * T.c ^ 2 * (∫ ξ, ⟪normalizedHarmonic u (ξ : 𝔼 6), sphereAverage u⟫ ^ 2
            ∂(sphereMeasure (𝔼 6)))
        - 2 * T.c * T.Yc * (T.a * ((∫ ξ, ⟪u ξ, sphereAverage u⟫
              * ⟪u ξ, normalizedHarmonic u (ξ : 𝔼 6)⟫ ∂(sphereMeasure (𝔼 6)))
                / √(firstHarmonicMass u))
            + (∫ ξ, ⟪u ξ, sphereAverage u⟫ * ⟪u ξ, corrMap u e T (ξ : 𝔼 6)⟫
              ∂(sphereMeasure (𝔼 6))) / √(firstHarmonicMass u))
        + ((2 * T.Tf * T.ℓ - Df * T.ℓ ^ 2)
            * (∫ ξ, ⟪normalizedHarmonic u (ξ : 𝔼 6), sphereAverage u⟫ ^ 2 ∂(sphereMeasure (𝔼 6)))
          + 2 * T.ℓ * T.K₁
            * ((∫ ξ, ⟪normalizedHarmonic u (ξ : 𝔼 6), sphereAverage u⟫ ^ 2
                ∂(sphereMeasure (𝔼 6)))
              + ∫ ξ, ⟪normalizedHarmonic u (ξ : 𝔼 6), sphereAverage u⟫
                * ⟪u ξ - sphereAverage u, normalizedHarmonic u (ξ : 𝔼 6)⟫ ∂(sphereMeasure (𝔼 6)))
          + 24.5 * T.ℓ * T.r * (∫ ξ, ⟪normalizedHarmonic u (ξ : 𝔼 6), sphereAverage u⟫
                * ⟪sphereAverage u, corrMap u e T (ξ : 𝔼 6)⟫ ∂(sphereMeasure (𝔼 6)))
          + 2 * T.ℓ * T.KZ * ∫ ξ, ⟪normalizedHarmonic u (ξ : 𝔼 6), sphereAverage u⟫
                * ⟪u ξ - sphereAverage u, corrMap u e T (ξ : 𝔼 6)⟫ ∂(sphereMeasure (𝔼 6)))
      ≤ -testTrace u e x T := by
  obtain ⟨-, -, hsum⟩ := normalized_frame hF hs
  have hp : ∑ i, x i * T.p i = 0 := by
    simp only [hdiag, ← Finset.mul_sum, Finset.sum_sub_distrib, hsum]
    norm_num
  have hR := currentDefect_eq hu hharm hF hs
  have hLA := currentLoss_eq (x := x) hu hs ht
  have hRd := linear_trace_eq hu hharm hF hs ht T hdiag hmix
  have htr := testTrace_eq_pairings hu hharm hF hs T hab hp hD
  have hY := (integral_sq_link_le hu hs (sphereAverage u)).1
  have hSp := correction_gain hu hF hs hη hdiag
  have hW := test_wedge_ge hu hs e (T := T) (by linarith) hcross
  have hDf' := hDf ((normalizedHarmonic u).adjoint (sphereAverage u))
  simp only [ContinuousLinearMap.adjoint_inner_right] at hDf'
  exact core_trace_scalar T hs (by linarith : 0 < linkEnergy u - 6) hr ha hab hD hR hLA hRd htr hrec
    hY hDf' hSp hW

end HarmonicMap
