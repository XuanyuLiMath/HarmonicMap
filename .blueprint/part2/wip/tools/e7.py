E={'CoreSeries':[('  simp only [e4, e5, mul_zero, mul_one, tsum_mul_left] at h','  simp only [e4, e5, mul_zero, tsum_mul_left] at h')],
'ComparisonCore':[('''          - ‖sphereAverage u‖ ^ 2 + 2 * weightedPair u 0 := by
  sorry
''','''          - ‖sphereAverage u‖ ^ 2 + 2 * weightedPair u 0 := by
  have ht0 : linkEnergy u - 6 ≠ 0 := by linarith
  have cu : Continuous fun ξ : sphere (0 : 𝔼 6) 1 => u ξ :=
    continuous_sphere_restrict hu.contDiffOn.continuousOn
  have cp := continuous_evenPart cu
  have cV : Continuous fun ξ : sphere (0 : 𝔼 6) 1 => ‖normalizedHarmonic u ξ‖ :=
    ((normalizedHarmonic u).continuous.comp continuous_subtype_val).norm
  have cζ : Continuous fun ξ : sphere (0 : 𝔼 6) 1 => lengthDefect u ξ :=
    continuous_const.sub (cV.pow 2)
  obtain ⟨-, -, hn0, -, -⟩ := degreeMass_sums hu
  obtain ⟨-, hN0, -⟩ := weighted_degree_zero hu hF hs
  have w6 := summable_even_weight hu hF hs hx (w := fun _ => 1) (C := 1) fun i => by
    have : 0 ≤ sphericalEigenvalue 6 (2 * i) := by
      rw [sphericalEigenvalue]; push_cast
      nlinarith [(Nat.cast_nonneg i : (0 : ℝ) ≤ i)]
    rw [abs_one]; linarith
  simp only [one_mul] at w6
  -- the mass of the even part
  have hP : ∫ ξ, ‖evenPart u ξ‖ ^ 2 ∂(sphereMeasure (𝔼 6)) = ∑' i : ℕ, degreeMass u (2 * i) := by
    have h1 := (reducedScalar_relations hu x hs ht).2.1
    have h2 : (linkEnergy u - 6) * (sixHarmonics u x).U = ∑' i : ℕ, degreeMass u (2 * i + 4) := by
      rw [SixHarmonics.U, ← tsum_mul_left]
      refine tsum_congr fun i => ?_
      rw [sixHarmonics_q (by omega), mul_div_cancel₀ _ ht0]
    have h3 := w6.1.sum_add_tsum_nat_add 2
    have e4 : ∀ i : ℕ, 2 * (i + 2) = 2 * i + 4 := fun i => by ring
    simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add, mul_zero, mul_one, hn0,
      e4] at h3
    rw [← h3, ← h2, h1]
    ring
  have i1 : Integrable (fun ξ : sphere (0 : 𝔼 6) 1 => ‖evenPart u ξ‖ ^ 2) (sphereMeasure (𝔼 6)) :=
    integrable_sphere_of_continuous 6 _ (cp.norm.pow 2)
  have i2 : Integrable (fun ξ : sphere (0 : 𝔼 6) 1 => lengthDefect u ξ * ‖evenPart u ξ‖ ^ 2)
      (sphereMeasure (𝔼 6)) := integrable_sphere_of_continuous 6 _ (cζ.mul (cp.norm.pow 2))
  have h4 := hasSum_even_weighted hu hF hs
  constructor
  · have h5 : (fun ξ : sphere (0 : 𝔼 6) 1 =>
        ‖normalizedHarmonic u (ξ : 𝔼 6)‖ ^ 2 * ‖evenPart u ξ‖ ^ 2)
        = fun ξ : sphere (0 : 𝔼 6) 1 =>
          ‖evenPart u ξ‖ ^ 2 - lengthDefect u ξ * ‖evenPart u ξ‖ ^ 2 := by
      funext ξ
      rw [lengthDefect]; ring
    rw [h5, integral_sub i1 i2, hP, ← h4.tsum_eq, ← w6.1.tsum_sub h4.summable]
    exact tsum_congr fun i => by ring
  · have cg : Continuous fun ξ : sphere (0 : 𝔼 6) 1 =>
        (⟪evenPart u ξ - sphereAverage u, sphereAverage u⟫ : ℝ) :=
      (cp.sub continuous_const).inner continuous_const
    have j1 : Integrable (fun ξ : sphere (0 : 𝔼 6) 1 =>
        ‖normalizedHarmonic u (ξ : 𝔼 6)‖ ^ 2 * ‖evenPart u ξ‖ ^ 2) (sphereMeasure (𝔼 6)) :=
      integrable_sphere_of_continuous 6 _ ((cV.pow 2).mul (cp.norm.pow 2))
    have j2 : Integrable (fun ξ : sphere (0 : 𝔼 6) 1 => ‖sphereAverage u‖ ^ 2
        * ‖normalizedHarmonic u (ξ : 𝔼 6)‖ ^ 2) (sphereMeasure (𝔼 6)) :=
      integrable_sphere_of_continuous 6 _ (continuous_const.mul (cV.pow 2))
    have j3 : Integrable (fun ξ : sphere (0 : 𝔼 6) 1 => 2 * (lengthDefect u ξ
        * (⟪evenPart u ξ - sphereAverage u, sphereAverage u⟫ : ℝ))) (sphereMeasure (𝔼 6)) :=
      integrable_sphere_of_continuous 6 _ (continuous_const.mul (cζ.mul cg))
    have j4 : Integrable (fun ξ : sphere (0 : 𝔼 6) 1 =>
        2 * (⟪evenPart u ξ - sphereAverage u, sphereAverage u⟫ : ℝ)) (sphereMeasure (𝔼 6)) :=
      integrable_sphere_of_continuous 6 _ (continuous_const.mul cg)
    have j12 : Integrable (fun ξ : sphere (0 : 𝔼 6) 1 =>
        ‖normalizedHarmonic u (ξ : 𝔼 6)‖ ^ 2 * ‖evenPart u ξ‖ ^ 2
          - ‖sphereAverage u‖ ^ 2 * ‖normalizedHarmonic u (ξ : 𝔼 6)‖ ^ 2)
        (sphereMeasure (𝔼 6)) := j1.sub j2
    have j123 : Integrable (fun ξ : sphere (0 : 𝔼 6) 1 =>
        ‖normalizedHarmonic u (ξ : 𝔼 6)‖ ^ 2 * ‖evenPart u ξ‖ ^ 2
          - ‖sphereAverage u‖ ^ 2 * ‖normalizedHarmonic u (ξ : 𝔼 6)‖ ^ 2
          + 2 * (lengthDefect u ξ * ⟪evenPart u ξ - sphereAverage u, sphereAverage u⟫))
        (sphereMeasure (𝔼 6)) := j12.add j3
    have h5 : (fun ξ : sphere (0 : 𝔼 6) 1 =>
        ‖normalizedHarmonic u (ξ : 𝔼 6)‖ ^ 2 * ‖evenPart u ξ - sphereAverage u‖ ^ 2)
        = fun ξ : sphere (0 : 𝔼 6) 1 =>
          (‖normalizedHarmonic u (ξ : 𝔼 6)‖ ^ 2 * ‖evenPart u ξ‖ ^ 2
            - ‖sphereAverage u‖ ^ 2 * ‖normalizedHarmonic u (ξ : 𝔼 6)‖ ^ 2
            + 2 * (lengthDefect u ξ * ⟪evenPart u ξ - sphereAverage u, sphereAverage u⟫))
            - 2 * ⟪evenPart u ξ - sphereAverage u, sphereAverage u⟫ := by
      funext ξ
      rw [lengthDefect, @norm_sub_sq_real, inner_sub_left, real_inner_self_eq_norm_sq]
      ring
    rw [h5, integral_sub j123 j4, integral_add j12 j3, integral_sub j1 j2, integral_const_mul,
      integral_const_mul, integral_const_mul, (lengthMean_mem hF hs).1, hN0,
      (evenPart_mean hu).1 (sphereAverage u)]
    ring
'''),
('''      + ∫ ξ, ⟪normalizedHarmonic u (ξ : 𝔼 6), sphereAverage u⟫ ^ 2 ∂(sphereMeasure (𝔼 6)) := by
  sorry
''','''      + ∫ ξ, ⟪normalizedHarmonic u (ξ : 𝔼 6), sphereAverage u⟫ ^ 2 ∂(sphereMeasure (𝔼 6)) := by
  have cu : Continuous fun ξ : sphere (0 : 𝔼 6) 1 => u ξ :=
    continuous_sphere_restrict hu.contDiffOn.continuousOn
  have cp := continuous_evenPart cu
  have cV : Continuous fun ξ : sphere (0 : 𝔼 6) 1 => normalizedHarmonic u ξ :=
    (normalizedHarmonic u).continuous.comp continuous_subtype_val
  let c := EuclideanSpace.basisFun (Fin 7) ℝ
  let L : (𝔼 6) →L[ℝ] ℝ := (innerSL ℝ (sphereAverage u)).comp (normalizedHarmonic u)
  have hL : ∀ v, ⟪normalizedHarmonic u v, sphereAverage u⟫ = L v := fun v => real_inner_comm _ _
  -- only the even part pairs with `f = V · ū`
  have h1 : ∫ ξ, ⟪normalizedHarmonic u (ξ : 𝔼 6), sphereAverage u⟫
        * ⟪u ξ, normalizedHarmonic u (ξ : 𝔼 6)⟫ ∂(sphereMeasure (𝔼 6))
      = ∫ ξ, ⟪normalizedHarmonic u (ξ : 𝔼 6), sphereAverage u⟫
        * ⟪normalizedHarmonic u (ξ : 𝔼 6), evenPart u ξ⟫ ∂(sphereMeasure (𝔼 6)) := by
    rw [(slope_pairings hu c 0).2.1]
    have h2 := integral_linear_mul_eq_sum c L
      (g := fun ξ => ⟪normalizedHarmonic u (ξ : 𝔼 6), evenPart u ξ⟫) (cV.inner cp)
    simp only [hL]
    rw [h2, Finset.sum_div]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [firstHarmonic_evenContraction hu]
    ring
  have h3 := integral_sq_contraction_mean hu hs
  have i1 : Integrable (fun ξ : sphere (0 : 𝔼 6) 1 =>
      (⟪normalizedHarmonic u (ξ : 𝔼 6), evenPart u ξ⟫ : ℝ) ^ 2) (sphereMeasure (𝔼 6)) :=
    integrable_sphere_of_continuous 6 _ ((cV.inner cp).pow 2)
  have i2 : Integrable (fun ξ : sphere (0 : 𝔼 6) 1 =>
      2 * (⟪normalizedHarmonic u (ξ : 𝔼 6), sphereAverage u⟫
        * ⟪normalizedHarmonic u (ξ : 𝔼 6), evenPart u ξ⟫ : ℝ)) (sphereMeasure (𝔼 6)) :=
    integrable_sphere_of_continuous 6 _
      (continuous_const.mul ((cV.inner continuous_const).mul (cV.inner cp)))
  have i3 : Integrable (fun ξ : sphere (0 : 𝔼 6) 1 =>
      (⟪normalizedHarmonic u (ξ : 𝔼 6), sphereAverage u⟫ : ℝ) ^ 2) (sphereMeasure (𝔼 6)) :=
    integrable_sphere_of_continuous 6 _ ((cV.inner continuous_const).pow 2)
  have i12 : Integrable (fun ξ : sphere (0 : 𝔼 6) 1 =>
      (⟪normalizedHarmonic u (ξ : 𝔼 6), evenPart u ξ⟫ : ℝ) ^ 2
        - 2 * (⟪normalizedHarmonic u (ξ : 𝔼 6), sphereAverage u⟫
        * ⟪normalizedHarmonic u (ξ : 𝔼 6), evenPart u ξ⟫ : ℝ)) (sphereMeasure (𝔼 6)) := i1.sub i2
  have h4 : (fun ξ : sphere (0 : 𝔼 6) 1 =>
      (⟪normalizedHarmonic u (ξ : 𝔼 6), evenPart u ξ - sphereAverage u⟫ : ℝ) ^ 2)
      = fun ξ : sphere (0 : 𝔼 6) 1 => (⟪normalizedHarmonic u (ξ : 𝔼 6), evenPart u ξ⟫ ^ 2
        - 2 * (⟪normalizedHarmonic u (ξ : 𝔼 6), sphereAverage u⟫
          * ⟪normalizedHarmonic u (ξ : 𝔼 6), evenPart u ξ⟫))
        + ⟪normalizedHarmonic u (ξ : 𝔼 6), sphereAverage u⟫ ^ 2 := by
    funext ξ
    rw [inner_sub_right]; ring
  rw [h4, integral_add i12 i3, integral_sub i1 i2, integral_const_mul] at h3
  have h5 : ∫ ξ, ⟪normalizedHarmonic u (ξ : 𝔼 6), evenPart u ξ⟫ ^ 2 ∂(sphereMeasure (𝔼 6))
      = evenContractionMass u := rfl
  rw [h5] at h3
  rw [h1]
  linarith
''')]}
