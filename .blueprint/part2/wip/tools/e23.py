E={'ExteriorGap':[('''      rw [integral_sub (cg q) ((integrable_sphere_of_continuous 6 _ ((cq q).pow 2)).const_mul 6),
        integral_const_mul]
''','''      have i4 : Integrable (fun ξ : sphere (0 : 𝔼 6) 1 =>
          6 * bivector (u ξ) (firstHarmonic u (ξ : 𝔼 6)) q ^ 2) (sphereMeasure (𝔼 6)) :=
        (integrable_sphere_of_continuous 6 _ ((cq q).pow 2)).const_mul 6
      rw [integral_sub (cg q) i4, integral_const_mul]
''')]}
