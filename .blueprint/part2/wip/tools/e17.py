E={'EvenWeighted':[('''  have h5 : weightedMass u 0 = _ := (by
    rw [weightedMass]
    simp_rw [← real_inner_self_eq_norm_sq]
    exact integral_lengthDefect_inner hF hs 0 0)
  rw [h5, weightedPair, integral_lengthDefect_inner hF hs, ← h2]
''','''  have h5 : weightedMass u 0
      = ∑ α, ⟪quadraticOp (fun i => sphereMul 6 (e i)) (fun i => 1 - x i)
          (harmonicProj 6 0 fun ξ => u ξ α), harmonicProj 6 0 fun ξ => u ξ α⟫ := by
    rw [weightedMass]
    simp_rw [← real_inner_self_eq_norm_sq]
    exact integral_lengthDefect_inner hF hs 0 0
  rw [h5, weightedPair, integral_lengthDefect_inner hF hs, zero_add, ← h2]
'''),
('''    rw [h2, integral_sub i1 i2, integral_const_mul, hζ, h1, hM]
    ring
  · sorry
''','''    rw [h2, integral_sub i1 i2, integral_const_mul, hζ, h1, hM]
    ring
  · -- `D'_0 = (5/4) |Vᵗ ū|² - (7/4) ‖Π_1 (V · ū)‖²`
    have hq : √(firstHarmonicMass u) ≠ 0 := (Real.sqrt_pos.mpr hs).ne'
    obtain ⟨a, ha⟩ : ∃ a, a = (normalizedHarmonic u).adjoint (sphereAverage u) := ⟨_, rfl⟩
    have hVa : ∀ ξ, ⟪normalizedHarmonic u ξ, sphereAverage u⟫ = ⟪ξ, a⟫ := fun ξ => by
      rw [ha, ContinuousLinearMap.adjoint_inner_right]
    obtain ⟨v, hv, hv1, hv2⟩ := exists_linear_mem (d := 6) a
    have t1 : transposeMass u 0 = ‖a‖ ^ 2 := by
      have h1 : firstHarmonic u = √(firstHarmonicMass u) • normalizedHarmonic u := by
        rw [normalizedHarmonic, smul_smul, mul_inv_cancel₀ hq, one_smul]
      have h2 : (firstHarmonic u).adjoint (sphereAverage u) = √(firstHarmonicMass u) • a := by
        rw [ha, h1, map_smulₛₗ]
        simp
      rw [transposeMass, integral_congr_ae (g := fun _ => firstHarmonicMass u * ‖a‖ ^ 2) ?_]
      · rw [integral_const]
        simp only [probReal_univ, one_smul]
        exact mul_div_cancel_left₀ _ hs.ne'
      · filter_upwards [h0] with ξ h
        rw [h, h2, norm_smul, mul_pow, Real.norm_eq_abs, sq_abs, Real.sq_sqrt hs.le]
    have t2 : raisedMass u 0 = ‖a‖ ^ 2 / 7 := by
      have h1 : (fun ξ : sphere (0 : 𝔼 6) 1 =>
          (⟪normalizedHarmonic u (ξ : 𝔼 6), harmonicPart u 0 ξ⟫ : ℝ))
          =ᵐ[sphereMeasure (𝔼 6)] v := by
        filter_upwards [h0, hv1] with ξ h h2
        rw [h, h2, hVa]
      rw [raisedMass, harmonicProj_of_ae_eq h1, zero_add,
        Submodule.starProjection_eq_self_iff.mpr hv, hv2]
      norm_num
    have t3 : ∫ ξ, ⟪normalizedHarmonic u (ξ : 𝔼 6), sphereAverage u⟫ ^ 2
        ∂(sphereMeasure (𝔼 6)) = ‖a‖ ^ 2 / 7 := by
      have h1 := inner_eq_integral_of_aeeq v v hv1 hv1
      rw [real_inner_self_eq_norm_sq, hv2] at h1
      norm_num at h1
      rw [h1]
      refine integral_congr_ae (Filter.Eventually.of_forall fun ξ => ?_)
      beta_reduce
      rw [hVa]; ring
    rw [contractionCost, t1, t2, t3, loweredMass, ite_eq_left rfl]
    push_cast
    ring
''')]}
