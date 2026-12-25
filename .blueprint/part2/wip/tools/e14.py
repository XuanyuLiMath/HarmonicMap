E={'ComparisonCore':[('''      rw [Core.sum]
      linear''','''      have hxD : (sixHarmonics u x).x = x := rfl
      have htD : (sixHarmonics u x).t = linkEnergy u - 6 := rfl
      rw [Core.sum]
      dsimp only
      rw [hxD, htD]
      linear'''),
('''  · linear_combination h1 (P.β * testTrace u e x T)
''','''  · linear_combination h1 (P.β * testTrace u e x T)

/-- The series over the degrees `j ≥ 4` in the core inequality converge. -/
theorem summable_core_terms (hu : IsSmoothLink 6 k u)
    (hharm : IsHarmonicMapOn (homExt u) (sphere 0 1)) (hF : IsSingularFrame u e x)
    (hs : 0 < firstHarmonicMass u) (ht : 6 < linkEnergy u) :
    Summable (fun i : ℕ => sphericalEigenvalue 6 (2 * i + 4) * (sixHarmonics u x).q (2 * i + 4)) ∧
    ∀ K : Core, K.D = sixHarmonics u x → Summable fun i : ℕ =>
      K.tail (fun j => contractionCost u j / (linkEnergy u - 6)) (2 * i + 4) := by
  obtain ⟨-, hx, -⟩ := normalized_frame hF hs
  refine ⟨(even_degree_identity (x := x) hu hs ht).2.1, fun K hK => ?_⟩
  have hinj : Function.Injective fun i : ℕ => i + 2 := fun i j h => by simpa using h
  have hl : ∀ i : ℕ, 0 ≤ sphericalEigenvalue 6 (2 * i) := fun i => by
    rw [sphericalEigenvalue]; push_cast
    nlinarith [(Nat.cast_nonneg i : (0 : ℝ) ≤ i)]
  have hν : ∀ i : ℕ, 0 ≤ 1 / nuDegree (2 * i) ∧ 1 / nuDegree (2 * i) ≤ 1 := fun i => by
    have h1 : 1 ≤ nuDegree (2 * i) := by
      rw [nuDegree]; push_cast
      nlinarith [(Nat.cast_nonneg i : (0 : ℝ) ≤ i)]
    exact ⟨by positivity, (div_le_one (by linarith)).mpr h1⟩
  have w1 := (summable_even_weight hu hF hs (hx 0)
    (w := fun i => sphericalEigenvalue 6 (2 * i)) (C := 1) fun i => by
      rw [abs_of_nonneg (hl i)]; linarith)
  have w2 := (summable_even_weight hu hF hs (hx 0) (w := fun _ => 1) (C := 1) fun i => by
    rw [abs_one]; linarith [hl i])
  have w3 := (summable_even_weight hu hF hs (hx 0)
    (w := fun i => 1 / nuDegree (2 * i)) (C := 1) fun i => by
      rw [abs_of_nonneg (hν i).1]; linarith [hl i, (hν i).2])
  have w4 := summable_contractionCost hu hharm hF hs ht (hx 0)
  have hs1 := ((((w1.1.mul_left (K.H + 0.3)).add (w2.1.mul_left (-24 * K.H - 1.8 + 8 * K.G
      + K.JStar + 36.25 * K.L₀))).add (w3.1.mul_left (100 * K.L₀))).sub
    (((w1.2.1.mul_left (0.4 - 0.13)).add (w2.2.1.mul_left (2.1 + 0.13 * 24 + 8 * K.G + K.JStar
      + 36.25 * K.L₀))).add (w3.2.1.mul_left (12.5 * K.L₀)))).sub (w4.mul_left (5 * K.L₀))
  refine ((hs1.comp_injective hinj).mul_left (1 / (linkEnergy u - 6))).congr fun i => ?_
  have e4 : 2 * (i + 2) = 2 * i + 4 := by ring
  simp only [Function.comp_apply, e4]
  rw [Core.tail, hK, sixHarmonics_q (by omega), (sixHarmonics_MN (by omega)).1, Comparison.Wj]
  ring
''')]}
