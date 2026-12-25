E={'EvenWeighted':[('public import P2.DirStep\n','public import P2.DirStep\npublic import P2.ParityParts\n'),
('''    hasSum_lengthDefect_mul hF hs (hsm α) (hsm α)
  sorry
''','''    hasSum_lengthDefect_mul hF hs (hsm α) (hsm α)
  have hP : ∀ j α, harmonicProj 6 j (fun ξ => 1 / 2 * (u ξ α + u (-ξ) α))
      = if Even j then harmonicProj 6 j (fun ξ => u ξ α) else 0 := fun j α =>
    harmonicProj_evenPart (contDiffOn_coord hu α) j
  simp only [hP] at h1
  -- the terms of odd degree vanish
  have hinj : Function.Injective fun i : ℕ => 2 * i := fun i j h => by simpa using h
  have h2 := (hinj.hasSum_iff fun j hj => ?_).mpr h1
  · convert h2 using 1
    · funext i
      have e1 : Even (2 * i) := even_two_mul i
      have e2 : Even (2 * i + 2) := by simp [parity_simps]
      simp only [Function.comp_apply, e1, e2, ite_true, Finset.sum_add_distrib]
      rw [weightedPair, integral_lengthDefect_inner hF hs, weightedMass]
      simp_rw [← real_inner_self_eq_norm_sq]
      rw [integral_lengthDefect_inner hF hs]
      have h3 : ∀ α, ⟪quadraticOp (fun i => sphereMul 6 (e i)) (fun i => 1 - x i)
            (harmonicProj 6 (2 * i + 2) fun ξ => u ξ α), harmonicProj 6 (2 * i) fun ξ => u ξ α⟫
          = ⟪quadraticOp (fun i => sphereMul 6 (e i)) (fun i => 1 - x i)
            (harmonicProj 6 (2 * i) fun ξ => u ξ α), harmonicProj 6 (2 * i + 2) fun ξ => u ξ α⟫ :=
        fun α => by rw [quadraticOp_symm hm, real_inner_comm]
      rw [Finset.sum_congr rfl fun α _ => h3 α]
      ring
    · have cu : Continuous fun ξ : sphere (0 : 𝔼 6) 1 => u ξ :=
        continuous_sphere_restrict hu.contDiffOn.continuousOn
      have cp := continuous_evenPart cu
      have cV : Continuous fun ξ : sphere (0 : 𝔼 6) 1 => ‖normalizedHarmonic u ξ‖ :=
        ((normalizedHarmonic u).continuous.comp continuous_subtype_val).norm
      have cζ : Continuous fun ξ : sphere (0 : 𝔼 6) 1 => lengthDefect u ξ :=
        continuous_const.sub (cV.pow 2)
      have h4 : ∀ (α : Fin (k + 1)) (ξ : sphere (0 : 𝔼 6) 1),
          1 / 2 * (u ξ α + u (-ξ) α) = evenPart u ξ α := fun α ξ => rfl
      simp only [h4]
      have cα : ∀ α, Continuous fun ξ : sphere (0 : 𝔼 6) 1 => evenPart u ξ α := fun α =>
        (EuclideanSpace.proj (𝕜 := ℝ) α).continuous.comp cp
      rw [← integral_finsetSum _ fun α _ => integrable_sphere_of_continuous 6
        (fun ξ : sphere (0 : 𝔼 6) 1 => lengthDefect u ξ * (evenPart u ξ α * evenPart u ξ α))
        (cζ.mul ((cα α).mul (cα α)))]
      refine integral_congr_ae (Filter.Eventually.of_forall fun ξ => ?_)
      beta_reduce
      rw [EuclideanSpace.real_norm_sq_eq, Finset.mul_sum]
      exact Finset.sum_congr rfl fun α _ => by ring
  · have e1 : ¬ Even j := fun h => hj ⟨j / 2, by
      obtain ⟨m, rfl⟩ := h
      show 2 * ((m + m) / 2) = m + m
      omega⟩
    have e2 : ¬ Even (j + 2) := by simpa [parity_simps] using e1
    simp only [e1, e2, ite_false, map_zero, inner_zero_left, add_zero, Finset.sum_const_zero]

/-- The terms of degree zero of the series of `ζ` and of the contraction cost. -/
theorem weighted_degree_zero (hu : IsSmoothLink 6 k u) (hF : IsSingularFrame u e x)
    (hs : 0 < firstHarmonicMass u) :
    weightedMass u 0 = 0 ∧
      ∫ ξ, lengthDefect u ξ * ⟪evenPart u ξ - sphereAverage u, sphereAverage u⟫
        ∂(sphereMeasure (𝔼 6)) = weightedPair u 0 ∧
      contractionCost u 0
        = 7 * ∫ ξ, ⟪normalizedHarmonic u (ξ : 𝔼 6), sphereAverage u⟫ ^ 2
            ∂(sphereMeasure (𝔼 6)) := by
  have cu : Continuous fun ξ : sphere (0 : 𝔼 6) 1 => u ξ :=
    continuous_sphere_restrict hu.contDiffOn.continuousOn
  have cp := continuous_evenPart cu
  have cV : Continuous fun ξ : sphere (0 : 𝔼 6) 1 => ‖normalizedHarmonic u ξ‖ :=
    ((normalizedHarmonic u).continuous.comp continuous_subtype_val).norm
  have cζ : Continuous fun ξ : sphere (0 : 𝔼 6) 1 => lengthDefect u ξ :=
    continuous_const.sub (cV.pow 2)
  have h0 := harmonicPart_zero hu
  have hζ : ∫ ξ, lengthDefect u ξ ∂(sphereMeasure (𝔼 6)) = 0 := by
    have i1 : Integrable (fun _ : sphere (0 : 𝔼 6) 1 => (1 : ℝ)) (sphereMeasure (𝔼 6)) :=
      integrable_sphere_of_continuous 6 _ continuous_const
    have i2 : Integrable (fun ξ : sphere (0 : 𝔼 6) 1 => ‖normalizedHarmonic u ξ‖ ^ 2)
        (sphereMeasure (𝔼 6)) := integrable_sphere_of_continuous 6 _ (cV.pow 2)
    simp only [lengthDefect]
    rw [integral_sub i1 i2, (lengthMean_mem hF hs).1]
    simp
  have hM : weightedMass u 0 = 0 := by
    rw [weightedMass, integral_congr_ae (g := fun ξ : sphere (0 : 𝔼 6) 1 =>
      ‖sphereAverage u‖ ^ 2 * lengthDefect u ξ) ?_, integral_const_mul, hζ, mul_zero]
    filter_upwards [h0] with ξ h
    rw [h]; ring
  refine ⟨hM, ?_, ?_⟩
  · sorry
  · sorry
''')]}
