E={'ComparisonCore':[('''    (Sf := P.β * (sl - T.Yc * T.c ^ 2 * F)) (c8.trans (le_of_eq (by rw [hsl]; ring)))
''','''    c8'
'''),('''  have hcol := core_collect hG.le hL hJ''','''  have c8' : 0 ≤ (P.β * (sl - T.Yc * T.c ^ 2 * F) - 35 * (Core.mk T P (sixHarmonics u x)).L₀ * F
      - P.Dm' * F + 2 * P.Dm' * gD)
      + (P.DF - 26.25 * (Core.mk T P (sixHarmonics u x)).L₀ - P.Dm')
        * firstHarmonicMass (evenContraction u)
      + P.CZ * ∫ ξ, ‖evenPart u ξ - sphereAverage u‖ ^ 2 ∂(sphereMeasure (𝔼 6)) := by
    refine c8.trans (le_of_eq ?_)
    rw [hsl]
    ring
  have hcol := core_collect hG.le hL hJ''')]}
