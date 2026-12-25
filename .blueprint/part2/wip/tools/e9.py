E={'CorePieces':[("          + β * T.ℓ * T.KZ * (7 * ∫ ξ, ⟪(ξ : 𝔼 6), e i⟫ * ⟪corrMap u e T (ξ : 𝔼 6), u ξ - sphereAverage u⟫ ∂(sphereMeasure (𝔼 6))))","          + β * T.ℓ * T.KZ * (7 * ∫ ξ, ⟪(ξ : 𝔼 6), e i⟫\n            * ⟪corrMap u e T (ξ : 𝔼 6), u ξ - sphereAverage u⟫ ∂(sphereMeasure (𝔼 6))))")],
'ComparisonCore':[('.Admissible u e) (hW0 : 0 < (Core.mk T P (sixHarmonics u x)).W)\n','.Admissible u e)\n    (hW0 : 0 < (Core.mk T P (sixHarmonics u x)).W)\n'),
('''    have hi : Integrable (fun ξ : sphere (0 : 𝔼 6) 1 => (⟪W (ξ : 𝔼 6), u ξ⟫ : ℝ) • u ξ)
        (sphereMeasure (𝔼 6)) := integrable_sphere_of_continuous 6 _ ((cW.inner cu).smul cu)
''','''    have cWu : Continuous fun ξ : sphere (0 : 𝔼 6) 1 => (⟪W (ξ : 𝔼 6), u ξ⟫ : ℝ) := cW.inner cu
    have hi : Integrable (fun ξ : sphere (0 : 𝔼 6) 1 => (⟪W (ξ : 𝔼 6), u ξ⟫ : ℝ) • u ξ)
        (sphereMeasure (𝔼 6)) := integrable_sphere_of_continuous 6 _ (cWu.smul cu)
'''),
('  obtain ⟨r1, -, r3, r4, r5⟩ := reducedScalar_relations hu x hs ht\n','  obtain ⟨-, -, r3, -, -, r6, r7⟩ := reducedScalar_relations hu x hs ht\n'),
('''    rw [mul_assoc, r3, (evenPart_mean hu).2]
    linarith
  sorry
''','''    rw [mul_assoc, r3, (evenPart_mean hu).2]
    linarith
  have hTp0 : 0 ≤ T.correction x := by
    rw [TestCoeffs.correction]
    exact Finset.sum_nonneg fun i _ => mul_nonneg (hx i) (sq_nonneg _)
  have hr2 : ((√(firstHarmonicMass u))⁻¹) ^ 2 = 1 / firstHarmonicMass u := by
    rw [inv_pow, Real.sq_sqrt hs.le, one_div]
  have hB : 0 ≤ ‖sphereAverage u‖ ^ 2 := sq_nonneg _
  have key := mean_absorption (L := (Core.mk T P (sixHarmonics u x)).Lc) hB hP0 hs hr2 hK.κ_pos
    hK.σ_pos (mul_pos ht0 r7) hW0.le hY0 hCQ hV0 hTp0 hPv (h1.trans (le_of_eq (by ring)))
    (h2.trans (mul_le_mul_of_nonneg_right hV1 (mul_nonneg hB hP0))) h3 hV2
  refine le_trans (le_of_eq ?_) key
  have hrφ : (Core.mk T P (sixHarmonics u x)).rφ * (2 * (Core.mk T P (sixHarmonics u x)).W)
      = 28 * (Core.mk T P (sixHarmonics u x)).G * lengthMean x
        + (Core.mk T P (sixHarmonics u x)).Lc * lengthWeight (firstHarmonicMass u) x
          / √(firstHarmonicMass u) := div_mul_cancel₀ _ (by positivity)
  have hrs : (√(firstHarmonicMass u))⁻¹ * √(firstHarmonicMass u) = 1 := inv_mul_cancel₀ hq.ne'
  simp only [div_eq_mul_inv] at hrφ ⊢
  generalize (√(firstHarmonicMass u))⁻¹ = r at *
  generalize ⟪sphereAverage u, weightedEvenMean u⟫ = pω at *
  linear_combination (-pω) * hrφ
    + (Core.mk T P (sixHarmonics u x)).Lc * ‖sphereAverage u‖ ^ 2 * hrs
''')]}
