E={'TestEstimate':[('theorem integral_mul_test_linear (hu : IsSmoothLink 6 k u) {g : sphere (0 : 𝔼 6) 1 → ℝ}\n    (hg','theorem integral_mul_test_linear {g : sphere (0 : 𝔼 6) 1 → ℝ}\n    (hg'),
('(g := fun ξ => (⟪u ξ, sphereAverage u⟫ : ℝ)) hu\n    (cu','(g := fun ξ => (⟪u ξ, sphereAverage u⟫ : ℝ))\n    (cu'),
('sphereAverage u⟫ : ℝ)) hu cf cu e T).1','sphereAverage u⟫ : ℝ)) cf cu e T).1'),
('sphereAverage u⟫ : ℝ)) hu cf\n','sphereAverage u⟫ : ℝ)) cf\n'),
('''    rw [← integral_add (integrable_sphere_of_continuous 6 _ (cf.mul (continuous_const.inner cW)))
      (integrable_sphere_of_continuous 6 _ (cf.mul ((cu.sub continuous_const).inner cW)))]
''','''    have j1 : Integrable (fun ξ : sphere (0 : 𝔼 6) 1 =>
        (⟪normalizedHarmonic u (ξ : 𝔼 6), sphereAverage u⟫ * ⟪sphereAverage u, W (ξ : 𝔼 6)⟫ : ℝ))
        (sphereMeasure (𝔼 6)) :=
      integrable_sphere_of_continuous 6 _ (cf.mul (continuous_const.inner cW))
    have j2 : Integrable (fun ξ : sphere (0 : 𝔼 6) 1 =>
        (⟪normalizedHarmonic u (ξ : 𝔼 6), sphereAverage u⟫
          * ⟪u ξ - sphereAverage u, W (ξ : 𝔼 6)⟫ : ℝ)) (sphereMeasure (𝔼 6)) :=
      integrable_sphere_of_continuous 6 _ (cf.mul ((cu.sub continuous_const).inner cW))
    rw [← integral_add j1 j2]
'''),
('''  rw [h1]
  have h3 : T.c / √(firstHarmonicMass u) * √(firstHarmonicMass u) = T.c := div_mul_cancel₀ _ hq
  sorry
''','''  rw [h1]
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
''')]}
