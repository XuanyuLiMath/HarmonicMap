E={'TestEstimate':[('  have a1 := (integral_mul_test_linear (g','  have a1 := (integral_mul_test_linear (u := u) (g'),
('  have a2 := (integral_mul_test_linear\n','  have a2 := (integral_mul_test_linear (u := u)\n'),
('  have a3 := integral_mul_test_linear\n','  have a3 := integral_mul_test_linear (u := u)\n'),
('* T.c * F) * h4\n\nend HarmonicMap','''* T.c * F) * h4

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

end HarmonicMap''')]}
