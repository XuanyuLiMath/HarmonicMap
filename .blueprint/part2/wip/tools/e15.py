E={'EvenWeighted':[('public import P2.ParityParts\n','public import P2.DirStep\n'),
('''  have h1 : MemLp (fun ξ : sphere (0 : 𝔼 6) 1 => g ξ) 2 (sphereMeasure (𝔼 6)) :=
    memLp_sphere_of_continuousOn_homExt 6 g hg.continuousOn
  sorry
''','''  have h1 : MemLp (fun ξ : sphere (0 : 𝔼 6) 1 => g ξ) 2 (sphereMeasure (𝔼 6)) :=
    memLp_sphere_of_continuousOn_homExt 6 g hg.continuousOn
  have h2 : MemLp (fun ξ : sphere (0 : 𝔼 6) 1 => g (-ξ)) 2 (sphereMeasure (𝔼 6)) := by
    have cg : Continuous fun ξ : sphere (0 : 𝔼 6) 1 => g ξ :=
      continuous_sphere_restrict hg.continuousOn
    have h3 : Continuous fun ξ : sphere (0 : 𝔼 6) 1 => g (-ξ) := cg.comp continuous_neg
    have : CompactSpace (sphere (0 : 𝔼 6) 1) := isCompact_iff_compactSpace.mp (isCompact_sphere 0 1)
    exact h3.memLp_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have h3 : (fun ξ : sphere (0 : 𝔼 6) 1 => 1 / 2 * (g ξ + g (-ξ)))
      = fun ξ : sphere (0 : 𝔼 6) 1 => 1 / 2 * g ξ + 1 / 2 * g (-ξ) := by
    funext ξ; ring
  rw [h3, harmonicProj_linear_combo (f := fun ξ : sphere (0 : 𝔼 6) 1 => g ξ)
    (g := fun ξ : sphere (0 : 𝔼 6) 1 => g (-ξ)) (1 / 2) (1 / 2) h1.coeFn_toLp.symm
    h2.coeFn_toLp.symm, harmonicProj_neg hg j, smul_smul, ← add_smul]
  split_ifs with hj
  · rw [hj.neg_one_pow]; norm_num
  · rw [(Nat.not_even_iff_odd.mp hj).neg_one_pow]; norm_num
'''),
('''/-- `u_0 = ū` almost everywhere. -/
theorem harmonicPart_zero (hu : IsSmoothLink 6 k u) :
    ∀ᵐ ξ ∂(sphereMeasure (𝔼 6)), harmonicPart u 0 ξ = sphereAverage u := by
  sorry
''','''/-- The coordinates of a link are smooth. -/
private theorem contDiffOn_coord (hu : IsSmoothLink 6 k u) (α : Fin (k + 1)) :
    ContDiffOn ℝ ∞ (homExt fun ξ => u ξ α) {0}ᶜ :=
  (EuclideanSpace.proj (𝕜 := ℝ) α).contDiff.comp_contDiffOn hu.contDiffOn

/-- The projection to degree zero of a coordinate is that of its mean. -/
theorem harmonicProj_zero_coord (hu : IsSmoothLink 6 k u) (α : Fin (k + 1)) :
    harmonicProj 6 0 (fun ξ => u ξ α) = harmonicProj 6 0 (fun _ => sphereAverage u α) := by
  obtain ⟨φ, -, h2⟩ := exists_harmonicProj_zero 6
  have cu : Continuous fun ξ : sphere (0 : 𝔼 6) 1 => u ξ :=
    continuous_sphere_restrict hu.contDiffOn.continuousOn
  have hi : Integrable (fun ξ : sphere (0 : 𝔼 6) 1 => u ξ) (sphereMeasure (𝔼 6)) :=
    integrable_sphere_of_continuous 6 _ cu
  have h3 : ∫ ξ, u ξ α ∂(sphereMeasure (𝔼 6)) = sphereAverage u α :=
    (EuclideanSpace.proj (𝕜 := ℝ) α).integral_comp_comm hi
  rw [h2 _ (contDiffOn_coord hu α), h2 (fun _ => sphereAverage u α) contDiffOn_const, h3]
  simp

/-- `u_0 = ū` almost everywhere. -/
theorem harmonicPart_zero (hu : IsSmoothLink 6 k u) :
    ∀ᵐ ξ ∂(sphereMeasure (𝔼 6)), harmonicPart u 0 ξ = sphereAverage u := by
  obtain ⟨φ, hφ, hφ1⟩ := exists_mem_of_harmonicPoly
    (P := (1 : MvPolynomial (Fin (6 + 1)) ℝ)) (MvPolynomial.isHomogeneous_one _ _) (by simp)
  have h1 : ∀ α, ∀ᵐ ξ ∂(sphereMeasure (𝔼 6)),
      harmonicProj 6 0 (fun ξ => u ξ α) ξ = sphereAverage u α := fun α => by
    have h2 : (fun _ : sphere (0 : 𝔼 6) 1 => sphereAverage u α)
        =ᵐ[sphereMeasure (𝔼 6)] ⇑(sphereAverage u α • φ) := by
      filter_upwards [Lp.coeFn_smul (sphereAverage u α) φ, hφ1] with ξ h2 h3
      rw [h2, Pi.smul_apply, h3, map_one, smul_eq_mul, mul_one]
    rw [harmonicProj_zero_coord hu, harmonicProj_of_ae_eq h2,
      Submodule.starProjection_eq_self_iff.mpr (Submodule.smul_mem _ _ hφ)]
    exact h2.symm
  filter_upwards [ae_all_iff.mpr h1] with ξ h3
  ext α
  exact h3 α

/-- `∫ ζ |p|² = ∑ (M'_j + 2 N'_j)` over the even degrees. -/
theorem hasSum_even_weighted (hu : IsSmoothLink 6 k u) (hF : IsSingularFrame u e x)
    (hs : 0 < firstHarmonicMass u) :
    HasSum (fun i : ℕ => weightedMass u (2 * i) + 2 * weightedPair u (2 * i))
      (∫ ξ, lengthDefect u ξ * ‖evenPart u ξ‖ ^ 2 ∂(sphereMeasure (𝔼 6))) := by
  have hm : ∀ i, HarmonicLadder 6 (sphericalHarmonic 6) (sphereMul 6 (e i)) :=
    fun i => sphere_harmonicLadder (e.norm_eq_one i)
  have hsm : ∀ α, ContDiffOn ℝ ∞ (homExt fun ξ => 1 / 2 * (u ξ α + u (-ξ) α)) {0}ᶜ := fun α =>
    contDiffOn_const.mul ((contDiffOn_coord hu α).add
      (contDiffOn_homExt_comp_neg (contDiffOn_coord hu α)))
  have h1 := hasSum_sum fun α (_ : α ∈ (Finset.univ : Finset (Fin (k + 1)))) =>
    hasSum_lengthDefect_mul hF hs (hsm α) (hsm α)
  sorry
''')]}
