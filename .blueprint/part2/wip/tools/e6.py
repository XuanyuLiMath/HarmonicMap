E={'CoreSeries':[('''  simp only [mul_add, mul_zero, mul_one, zero_add] at h
  simp only [tsum_mul_left] at h
''','''  have e4 : ∀ i : ℕ, 2 * (i + 2) = 2 * i + 4 := fun i => by ring
  have e5 : ∀ i : ℕ, 2 * (i + 1) = 2 * i + 2 := fun i => by ring
  simp only [e4, e5, mul_zero, mul_one, tsum_mul_left] at h
''')]}
