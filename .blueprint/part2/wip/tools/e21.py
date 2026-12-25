E={'QuadraticLadder':[('''@[expose] public section
''','''/-!
# The quadratic operator on a harmonic ladder

`main.tex` lines 2883–2996, in an abstract Hilbert space with a harmonic ladder: norms and energies
of `∑ c_i m_i²` on one degree, the coupling between the degrees `j` and `j + 2`, and the bounds
(E.PL), (E.Q) and (E.27) for the pairings `N_j` and `M_j`.
-/

@[expose] public section
'''),('''      fun α => by have hq := sum_normSq_step hm hsum hcard7 1 (hφ 2 α); norm_num at hq; linarith [hq]
''','''      fun α => by
        have hq := sum_normSq_step hm hsum hcard7 1 (hφ 2 α)
        norm_num at hq
        linarith [hq]
'''),('''    nlinarith [hq6, hq5, mul_le_mul_of_nonneg_left hle (show (0 : ℝ) ≤ 4 * (l : ℝ) + 14 by positivity)]
''','''    nlinarith [hq6, hq5,
      mul_le_mul_of_nonneg_left hle (show (0 : ℝ) ≤ 4 * (l : ℝ) + 14 by positivity)]
''')],
'DefsLengthCertificate':[('''multiple `lam` of the comparison remainder. Nonnegativity of `lengthCertificate` on `[0, a]` yields a
''','''multiple `lam` of the comparison remainder. Nonnegativity of `lengthCertificate` on `[0, a]` yields
a ''')],
'PowerFormComparison':[('''      HasDerivAt (fun t => (1 + t + ε)⁻¹) (-1 / (1 + powerForm p 1 ξ + ε) ^ 2) (powerForm p 1 ξ) := by
''','''      HasDerivAt (fun t => (1 + t + ε)⁻¹) (-1 / (1 + powerForm p 1 ξ + ε) ^ 2)
        (powerForm p 1 ξ) := by
'''),('''          + (d ^ 2 - 2 * d) * (∑ i, p i ^ 1 * (↑ξ : 𝔼 6) i ^ 2) + d ^ 2 * (∑ i, (↑ξ : 𝔼 6) i ^ 2) := by
''','''          + (d ^ 2 - 2 * d) * (∑ i, p i ^ 1 * (↑ξ : 𝔼 6) i ^ 2)
          + d ^ 2 * (∑ i, (↑ξ : 𝔼 6) i ^ 2) := by
''')],
'LengthCertificateCore':[('''theorem lengthCertificate_nonneg_of_endpoints {r c0 c1 ε lam e01 e10 e11 q00 q01 q1 q2 d0 d1 d φ : ℝ}
''','''theorem lengthCertificate_nonneg_of_endpoints
    {r c0 c1 ε lam e01 e10 e11 q00 q01 q1 q2 d0 d1 d φ : ℝ}
'''),('''    0 ≤ lengthCertificate r (c0 + c1 * d) ε lam (e01 * d) (e10 + e11 * d) (q00 + q01 * d) q1 q2 d φ := by
''','''    0 ≤ lengthCertificate r (c0 + c1 * d) ε lam (e01 * d) (e10 + e11 * d) (q00 + q01 * d) q1 q2 d
      φ := by
''')],
'LengthCertLowLarge':[('''/-- The certificate for the row `r = 17/20` is nonnegative for `1/5 ≤ d ≤ 27/20` and `0 ≤ φ ≤ 13/8`. -/
''','''/-- The certificate for the row `r = 17/20` is nonnegative for `1/5 ≤ d ≤ 27/20` and
`0 ≤ φ ≤ 13/8`. -/
''')],
'LengthVarianceRegimes':[('''    (∫ ξ, (firstLength x ξ ^ 2 - 2 * (17 / 20) * firstLength x ξ - (-7 / 10 + 51 / 2000 * spread x)) ^ 2
''','''    (∫ ξ, (firstLength x ξ ^ 2 - 2 * (17 / 20) * firstLength x ξ
          - (-7 / 10 + 51 / 2000 * spread x)) ^ 2
''')]}
