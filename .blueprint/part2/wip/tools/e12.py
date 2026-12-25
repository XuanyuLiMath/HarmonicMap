E={'ComparisonCore':[("  have hcol := core_collect hG.le hL hJ","  have hcol := core_collect (cD := P.cD) (cE := P.cE) hG.le hL hJ"),
('''    (core_mean_series hu hF hs ht (hx 0)) cp2 cP
  sorry
''','''    (core_mean_series hu hF hs ht (hx 0)) cp2 cP
  have hkE : (sixHarmonics u x).kE + (sixHarmonics u x).deltaPhi
      = 1 + (1 + (sixHarmonics u x).w) * (sixHarmonics u x).m := by
    rw [SixHarmonics.kE]; ring
  have hB : (linkEnergy u - 6) * (sixHarmonics u x).eStar = ‖sphereAverage u‖ ^ 2 :=
    mul_div_cancel₀ _ ht0'
  obtain ⟨jV, hjV⟩ : ∃ jV, jV = (∫ ξ, ⟪u ξ, sphereAverage u⟫
      * ⟪u ξ, normalizedHarmonic u (ξ : 𝔼 6)⟫ ∂(sphereMeasure (𝔼 6)))
        / √(firstHarmonicMass u) := ⟨_, rfl⟩
  obtain ⟨jZ, hjZ⟩ : ∃ jZ, jZ = (∫ ξ, ⟪u ξ, sphereAverage u⟫
      * ⟪u ξ, corrMap u e T (ξ : 𝔼 6)⟫ ∂(sphereMeasure (𝔼 6)))
        / √(firstHarmonicMass u) := ⟨_, rfl⟩
  rw [← hjV, ← hjZ] at hcol h_tr
  obtain ⟨p2, hp2⟩ : ∃ p2, p2 = ∫ ξ, ‖evenPart u ξ‖ ^ 2 ∂(sphereMeasure (𝔼 6)) := ⟨_, rfl⟩
  rw [← hp2] at hcol h_tr
  have key := core_final (t := linkEnergy u - 6) (β := P.β) (η := P.η) (ρ := T.ρ) (T₀ := T.T₀)
    (A' := T.A') (h₀ := T.h₀) (Yc := T.Yc) (a := T.a) (c := T.c)
    (BS := (T.L + 0.8 * T.A' * (sixHarmonics u x).z + 4.8 * T.A' * ((sixHarmonics u x).w
      + (sixHarmonics u x).z / 18) + T.T₀ * spread x) / 18 + T.α * P.ρ₁)
    (F₀ := (Core.mk T P (sixHarmonics u x)).F₀) (F₁ := (Core.mk T P (sixHarmonics u x)).F₁)
    (m := (sixHarmonics u x).m)
    (M := 0.852 + 0.308 * spreadGain x - 0.02 * (sixHarmonics u x).z) (d₀ := spread x) (X := x 0)
    (kδ := (sixHarmonics u x).deltaPhi) (kE := (sixHarmonics u x).kE)
    (wz := 1 - 18 * ((sixHarmonics u x).w / (sixHarmonics u x).z)) (rO := (sixHarmonics u x).rOdd)
    (R₁ := (31.25 * evenWedgeMass u + 0.8 * currentDefect u) / firstHarmonicMass u)
    (R₂ := wedgeDefect u / firstHarmonicMass u)
    (Xd := 5.25 * (T.r - 1) * oddReserve u e T - diagSquare u e x T)
    (Yd := 2 * T.a * (T.r - 1) * ((sixHarmonics u x).m
      - (1 - x 6) * ((sixHarmonics u x).w / (sixHarmonics u x).z)))
    (PP := evenContractionMass u) (p2 := p2) (cD := P.cD) (cE := P.cE)
    (mt := ‖sphereAverage u‖ ^ 2 * (2 * T.c * (T.Pc * T.C₁ / T.Dp (linkEnergy u - 6))
      - 6.25 * T.c ^ 2 * (1 + T.r * (sixHarmonics u x).w)
      + T.Pc ^ 2 * T.c ^ 2 * (sixHarmonics u x).z * (sixHarmonics u x).eStar
        / T.Dp (linkEnergy u - 6)))
    (F := F) (jV := jV) (jZ := jZ) (sl := sl) (tr := testTrace u e x T)
    (S := stressSum (sixHarmonics u x))
    (total := (Core.mk T P (sixHarmonics u x)).sum
      (fun j => contractionCost u j / (linkEnergy u - 6)))
    (G := (Core.mk T P (sixHarmonics u x)).G) (H := (Core.mk T P (sixHarmonics u x)).H)
    (L₀ := (Core.mk T P (sixHarmonics u x)).L₀) (J := (Core.mk T P (sixHarmonics u x)).JStar)
    (Lc := (Core.mk T P (sixHarmonics u x)).Lc) rfl rfl rfl rfl rfl rfl
    (hcol.trans (le_of_eq (by ring)))
    (le_trans (le_of_eq (by rw [hsl, Core.F₀, Core.F₁]; ring)) h_tr)
    (by rw [stressSum]; change _ = _; ring)
    (by
      rw [Core.sum]
      linear_combination ((Core.mk T P (sixHarmonics u x)).meanCoeff
        - P.κ * (linkEnergy u - 6) * (sixHarmonics u x).R₀ - P.σ - P.β * P.cE) * hB)
  rw [hkE] at key
  have h1 : ∀ y : ℝ, y / (linkEnergy u - 6) * (linkEnergy u - 6) = y := fun y =>
    div_mul_cancel₀ y ht0'
  refine le_of_mul_le_mul_left (le_trans (le_of_eq ?_) (key.trans (le_of_eq ?_))) ht0
  · linear_combination h1 (P.β * (5.25 * (T.r - 1) * oddReserve u e T - diagSquare u e x T))
  · linear_combination h1 (P.β * testTrace u e x T)
''')]}
