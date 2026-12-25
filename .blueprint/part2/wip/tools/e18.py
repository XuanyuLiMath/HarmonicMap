E={'StressEven':[('''  push_cast
  constructor
  · nlinarith
  · nlinarith

/-- **The even''','''  push_cast
  constructor
  · nlinarith
  · nlinarith [sq_nonneg (2 * (i : ℝ) + 8 - 15.5)]

/-- **The even'''),
('''    rw [eQ]
    exact h.two hX hθ
''','''    have eV : (stressCore β (sixHarmonics u x)).P.Vc = 1.12 * spread x := rfl
    have eE : (stressCore β (sixHarmonics u x)).P.cE = 0.685 := rfl
    have eZ : (stressCore β (sixHarmonics u x)).P.CZ = 0.078 * β := rfl
    have eX : (sixHarmonics u x).x 0 = x 0 := rfl
    rw [eQ, eV, eE, eZ, eX]
    exact (h.two hX hθ).trans (le_of_eq (by ring))
'''),
('''(by linarith [hx 0])
      (by positivity)
    linarith

end HarmonicMap''','''(by linarith [hx 0])
      (mul_nonneg (by norm_num) h3)
    linarith

end HarmonicMap''')]}
