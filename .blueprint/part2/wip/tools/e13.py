E={'ComparisonCore':[('''    rw [SixHarmonics.kE]; ring
''','''    have h1 : (1 + (sixHarmonics u x).w) * (sixHarmonics u x).s = 1 := by
      change (1 + (1 - firstHarmonicMass u) / firstHarmonicMass u) * firstHarmonicMass u = 1
      field_simp
      ring
    have h2 : (sixHarmonics u x).s ≠ 0 := hs.ne'
    have h3 : (sixHarmonics u x).m / (sixHarmonics u x).s
        = (1 + (sixHarmonics u x).w) * (sixHarmonics u x).m := by
      rw [div_eq_iff h2]
      linear_combination (-(sixHarmonics u x).m) * h1
    rw [SixHarmonics.deltaPhi, h3]
    ring
'''),
('''  rw [← hp2] at hcol h_tr
''','''  rw [← hp2] at hcol h_tr
  have hS := stressSum_mul (u := u) (x := x)
  obtain ⟨S₁, hS₁⟩ : ∃ S₁, S₁ = ∑' i : ℕ, (0.3 * (sphericalEigenvalue 6 (2 * i) - 6)
        * (sixHarmonics u x).q (2 * i)
      + (0.13 * (sphericalEigenvalue 6 (2 * i) - 24) - 0.4 * sphericalEigenvalue 6 (2 * i)
          - 2.1) * (sixHarmonics u x).M (2 * i)
      + 0.18 * (cDegree (2 * i) - 22) * (sixHarmonics u x).N (2 * i)) := ⟨_, rfl⟩
  rw [← hS₁] at hcol hS
  have htr' : P.β * ((linkEnergy u - 6) * ((Core.mk T P (sixHarmonics u x)).F₀
        - (Core.mk T P (sixHarmonics u x)).F₁ * (sixHarmonics u x).m
        + ((T.L + 0.8 * T.A' * (sixHarmonics u x).z + 4.8 * T.A' * ((sixHarmonics u x).w
          + (sixHarmonics u x).z / 18) + T.T₀ * spread x) / 18 + T.α * P.ρ₁)
          * (1 - 18 * ((sixHarmonics u x).w / (sixHarmonics u x).z))
        + T.T₀ * (sixHarmonics u x).deltaPhi)
      + T.A' * ((31.25 * evenWedgeMass u + 0.8 * currentDefect u) / firstHarmonicMass u)
      + T.h₀ * (wedgeDefect u / firstHarmonicMass u)
      + (5.25 * (T.r - 1) * oddReserve u e T - diagSquare u e x T - P.cD * evenContractionMass u
        - P.cE * p2)
      + (linkEnergy u - 6) * P.η * (5 * T.ρ * (sixHarmonics u x).kE + 2 * T.a * (T.r - 1)
        * ((sixHarmonics u x).m - (1 - x 6) * ((sixHarmonics u x).w / (sixHarmonics u x).z)))
      + ‖sphereAverage u‖ ^ 2 * (2 * T.c * (T.Pc * T.C₁ / T.Dp (linkEnergy u - 6))
        - 6.25 * T.c ^ 2 * (1 + T.r * (sixHarmonics u x).w)
        + T.Pc ^ 2 * T.c ^ 2 * (sixHarmonics u x).z * (sixHarmonics u x).eStar
          / T.Dp (linkEnergy u - 6)) - T.Yc * T.c ^ 2 * F
      - 2 * T.c * T.Yc * (T.a * jV + jZ) + sl) ≤ P.β * -testTrace u e x T := by
    refine le_trans (le_of_eq ?_) h_tr
    congr 1
    rw [hsl]
    dsimp only [Core.F₀, Core.F₁]
    ring
'''),
('''    (hcol.trans (le_of_eq (by ring)))
    (le_trans (le_of_eq (by rw [hsl, Core.F₀, Core.F₁]; ring)) h_tr)
    (by rw [stressSum]; change _ = _; ring)
    (by
      rw [Core.sum]
      linear''','''    (S₁ := S₁) (hcol.trans (le_of_eq (by ring))) htr' hS
    (by
      rw [Core.sum]
      linear'''),
('''/-- **The core inequality** (''','''/-- The left side of (E.B1), multiplied by `t`. -/
theorem stressSum_mul : (linkEnergy u - 6) * stressSum (sixHarmonics u x)
    = (linkEnergy u - 6) * (-0.66 + (0.852 + 0.308 * spreadGain x - 0.02 * (sixHarmonics u x).z)
        * (sixHarmonics u x).m
      + 0.02 * spread x * (1 - 18 * ((sixHarmonics u x).w / (sixHarmonics u x).z))
      - (0.10 + 0.13 * (x 0 - 1)) * (sixHarmonics u x).rOdd
      + 0.36 * (sixHarmonics u x).deltaPhi
      + ∑' i : ℕ, (0.3 * (sphericalEigenvalue 6 (2 * i) - 6) * (sixHarmonics u x).q (2 * i)
        + (0.13 * (sphericalEigenvalue 6 (2 * i) - 24) - 0.4 * sphericalEigenvalue 6 (2 * i)
            - 2.1) * (sixHarmonics u x).M (2 * i)
        + 0.18 * (cDegree (2 * i) - 22) * (sixHarmonics u x).N (2 * i))) := rfl

/-- **The core inequality** ('''),
('''  have hcol := core_collect (cD := P.cD) (cE := P.cE) hG.le hL hJ (sq_nonneg ‖sphereAverage u‖) hμ0''','''  have hcol := core_collect (cD := P.cD) (cE := P.cE) hG.le hL hJ
    (sq_nonneg ‖sphereAverage u‖) hμ0''')]}
