E={'CorePieces':[('    {L₀ J Dm\' : ℝ} (hL : 0 ≤ L₀) (hLJ : 2.5 * L₀ ≤ J) (hD0 : 0 ≤ Dm\')\n','    {L₀ J Dm\' : ℝ} (hL : 0 ≤ L₀) (hLJ : 2.5 * L₀ ≤ J)\n'),
('''  exact degree_two_exterior_le (θn := (sixHarmonics u x).θ * degreeMass u 2) hL hLJ hD0 hD
    (by linarith) (transposeMass_le hF hs 2) (by linarith) (by linarith)
''','''  have e4 : 9 * (loweredWedgeMass u + loweredMass u 2)
      = 2 * ((sixHarmonics u x).θ * degreeMass u 2) + transposeMass u 2 + 7 * loweredMass u 2
        - 11 * raisedMass u 2 := by linarith
  have e5 : loweredWedgeMass u
      ≤ 4 / 9 * ((sixHarmonics u x).θ * degreeMass u 2) - 2 / 7 * loweredMass u 2 := by linarith
  have e6 : loweredMass u 2 ≤ 14 / 9 * ((sixHarmonics u x).θ * degreeMass u 2) := by linarith
  exact degree_two_exterior_le hL hLJ hD e4 (transposeMass_le hF hs 2) e5 e6
'''),
('''    simp only [real_inner_comm (normalizedHarmonic u _) (sphereAverage u)] at h ⊢
    rw [h]
''','''    rw [h]
'''),
('''  rw [Core.projectionCost, hK, h7]
  field_simp
  ring
''','''  rw [Core.projectionCost, hK, h7]
  field_simp
'''),
('''        * (k₁ * firstHarmonic (evenContraction u) (e i) + β * T.ℓ * T.KZ * (7 * ∫ ξ, ⟪(ξ : 𝔼 6), e i⟫
          * ⟪corrMap''','''        * (k₁ * firstHarmonic (evenContraction u) (e i)
          + β * T.ℓ * T.KZ * (7 * ∫ ξ, ⟪(ξ : 𝔼 6), e i⟫ * ⟪corrMap''')]}
