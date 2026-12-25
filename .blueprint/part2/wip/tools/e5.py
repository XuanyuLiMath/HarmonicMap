E={'CoreSeries':[('''    exact ⟨mul_div_cancel₀ _ ht0, mul_div_cancel₀ _ ht0, mul_div_cancel₀ _ ht0⟩
  sorry
''','''    exact ⟨mul_div_cancel₀ _ ht0, mul_div_cancel₀ _ ht0, mul_div_cancel₀ _ ht0⟩
  have s1 : Summable fun i : ℕ => (linkEnergy u - 6) * (0.3 * (sphericalEigenvalue 6 (2 * i) - 6)
        * (sixHarmonics u x).q (2 * i)
      + (0.13 * (sphericalEigenvalue 6 (2 * i) - 24) - 0.4 * sphericalEigenvalue 6 (2 * i)
          - 2.1) * (sixHarmonics u x).M (2 * i)
      + 0.18 * (cDegree (2 * i) - 22) * (sixHarmonics u x).N (2 * i)) := by
    refine ((w1.add w2).add w3).congr fun i => ?_
    obtain ⟨q1, q2, q3⟩ := hq i
    rw [← q1, ← q2, ← q3]
    ring
  have s2 : Summable fun i : ℕ => (36.25 + 100 / nuDegree (2 * i)) * degreeMass u (2 * i)
      - (36.25 + 12.5 / nuDegree (2 * i)) * weightedMass u (2 * i)
      - 5 * contractionCost u (2 * i) - 52.5 * weightedPair u (2 * i) :=
    ((w4.sub w5).sub ((summable_contractionCost hu hharm hF hs ht hx).mul_left 5)).sub
      (w6.2.2.mul_left 52.5)
  have s3 : Summable fun i : ℕ => degreeMass u (2 * i) - weightedMass u (2 * i)
      - 2 * weightedPair u (2 * i) := (w6.1.sub w6.2.1).sub (w6.2.2.mul_left 2)
  have s5 : Summable fun i : ℕ => (linkEnergy u - 6) * (K.A (2 * i) * K.D.N (2 * i)) := by
    refine w8.congr fun i => ?_
    rw [hK, ← (hq i).2.2]
    ring
  have h := tsum_split_degrees s1 s2 s3 w7 s5 (c₂ := K.L₀) (c₃ := 8 * K.G + K.JStar) (c₄ := K.H)
    (g := fun i => (linkEnergy u - 6)
      * K.tail (fun j => contractionCost u j / (linkEnergy u - 6)) (2 * i)) fun i => by
    obtain ⟨q1, q2, q3⟩ := hq i
    have c1 : contractionCost u (2 * i)
        = (linkEnergy u - 6) * (contractionCost u (2 * i) / (linkEnergy u - 6)) :=
      (mul_div_cancel₀ _ ht0).symm
    rw [← q1, ← q2, ← q3, Core.tail, Core.A, Comparison.Wj, hK]
    nth_rewrite 1 [c1]
    generalize contractionCost u (2 * i) / (linkEnergy u - 6) = c
    ring
  simp only [mul_add, mul_zero, mul_one, zero_add] at h
  simp only [tsum_mul_left] at h
  -- the degrees zero and two
  have n0 : nuDegree 0 = 4 := by norm_num [nuDegree]
  have n2 : nuDegree 2 = 18 := by norm_num [nuDegree]
  have l0 : sphericalEigenvalue 6 0 = 0 := by norm_num [sphericalEigenvalue]
  have l2 : sphericalEigenvalue 6 2 = 14 := by norm_num [sphericalEigenvalue]
  have q0 := hq 0
  have q2 := hq 1
  simp only [mul_zero, mul_one] at q0 q2
  have g0 : (linkEnergy u - 6)
      * K.tail (fun j => contractionCost u j / (linkEnergy u - 6)) 0
      = (-24 * K.H - 1.8 + 8 * K.G + K.JStar + 61.25 * K.L₀) * ‖sphereAverage u‖ ^ 2
        - 35 * K.L₀ * ∫ ξ, ⟪normalizedHarmonic u (ξ : 𝔼 6), sphereAverage u⟫ ^ 2
            ∂(sphereMeasure (𝔼 6)) := by
    have c1 : (linkEnergy u - 6) * (contractionCost u 0 / (linkEnergy u - 6))
        = contractionCost u 0 := mul_div_cancel₀ _ ht0
    rw [hC0] at c1
    have q0' := q0.2.1
    rw [hM0] at q0'
    have q0'' := q0.1
    rw [hn0] at q0''
    rw [Core.tail, Comparison.Wj, hK, n0, l0, hC0]
    linear_combination (-24 * K.H - 1.8 + 8 * K.G + K.JStar + 61.25 * K.L₀) * q0''
      - (0.4 * 0 + 2.1 - 0.13 * (0 - 24) + 8 * K.G + K.JStar + K.L₀ * (36.25 + 12.5 / 4)) * q0'
      - 5 * K.L₀ * c1
  have g2 : (linkEnergy u - 6)
      * K.tail (fun j => contractionCost u j / (linkEnergy u - 6)) 2
      = (-10 * K.H + 2.4 + 8 * K.G + K.JStar + K.L₀ * (36.25 + 100 / 18)) * degreeMass u 2
        - (9 + 8 * K.G + K.JStar + K.L₀ * (36.25 + 12.5 / 18)) * weightedMass u 2
        - 5 * K.L₀ * contractionCost u 2 := by
    have c1 : (linkEnergy u - 6) * (contractionCost u 2 / (linkEnergy u - 6))
        = contractionCost u 2 := mul_div_cancel₀ _ ht0
    rw [Core.tail, Comparison.Wj, hK, n2, l2]
    linear_combination (-10 * K.H + 2.4 + 8 * K.G + K.JStar + K.L₀ * (36.25 + 100 / 18)) * q2.1
      - (9 + 8 * K.G + K.JStar + K.L₀ * (36.25 + 12.5 / 18)) * q2.2.1 - 5 * K.L₀ * c1
  have a0 : (linkEnergy u - 6) * (K.A 0 * K.D.N 0) = -((K.W + 2 * K.JStar) * weightedPair u 0) := by
    have c0 : cDegree 0 = -8 := by norm_num [cDegree]
    rw [Core.A, Core.W, hK, c0]
    linear_combination (0.18 * (-8 - 22) - 16 * K.G - 52.5 * K.L₀ - 2 * K.JStar) * q0.2.2
  rw [g0, g2, a0] at h
  linarith
''')]}
