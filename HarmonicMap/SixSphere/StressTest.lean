module

public import HarmonicMap.SixSphere.StressCore

/-!
# II.5: an eight-column test using the stress identity

`main.tex` lines 1919–2288. The test is `stressTest x`, with a diagonal correction. The column
argument of II.2 is refined for the odd part of the link; the comparison of II.3 with the third
harmonic then gives one inequality for each of the two weights `β = .28` and `β = .39`.
-/

@[expose] public section

namespace HarmonicMap

/-- **Chapter II.5.** The bounds (E.1) and (E.13) imply the bounds (E.17). In particular the
smallest singular value is positive. -/
theorem spreadBounds_of_reducedBounds {k : ℕ} (hk : 7 ≤ k)
    {u : EuclideanSpace ℝ (Fin 7) → EuclideanSpace ℝ (Fin (k + 1))} (hu : IsStableLink 6 k u)
    {e : OrthonormalBasis (Fin 7) ℝ (EuclideanSpace ℝ (Fin 7))} {x : Fin 7 → ℝ}
    (hF : IsSingularFrame u e x) (h1 : (sixScalars u x).InitialBounds)
    (h13 : (sixScalars u x).ReducedBounds) : (sixScalars u x).SpreadBounds := by
  obtain ⟨hs, ht, -⟩ := initial_scalars h1
  have hu' : IsSmoothLink 6 k u := hu.toIsSmoothLink
  obtain ⟨b1, b2, -, -, b5, -, -, -, -, b10, -, -, -, -, -, b16, b17, b18, -, -⟩ :=
    stress_scalar_bounds (D := sixHarmonics u x) h1 h13 (energy_gap hu')
  have hX : x 0 < 1.95 := h13.X_lt
  have hx : ∀ i, 0 ≤ x i := h1.x_nonneg
  have hsum : ∑ i, x i = 7 := h1.sum_x
  have hd0 : 0 ≤ spread x := b16
  have hd1 : spread x < 0.20 := b17
  obtain ⟨hδ0, hδ1, -⟩ := stress_axis hx hF.antitone hX rfl
  obtain ⟨d1, d2⟩ := stress_delta hsum (δ := min (x 6) 0.16) rfl
  have hm : (sixHarmonics u x).m = spread x / (sixHarmonics u x).z := rfl
  -- the first weight excludes `d ≥ .1176`
  have hd : spread x < 0.1176 := by
    by_contra hcon
    have h := stress_comparison hk hu hF h1 h13 (Or.inl ⟨rfl, rfl⟩)
    rw [zero_mul, add_zero] at h
    exact stress_row_one b1 b2.le hδ0 hδ1 (d2 (not_lt.mp hcon)) (not_lt.mp hcon) hd1.le hm rfl h
  -- the second weight bounds `z` and the mean
  have h := stress_comparison hk hu hF h1 h13 (Or.inr ⟨rfl, rfl, hd⟩)
  rw [d1 hd] at h
  obtain ⟨-, r2, r3⟩ := stress_row_two b1 b2.le b5 hd0 hd hm rfl h
  have hxi : ∀ i, |x i - 1| < 0.84 := fun i => by
    have h2 := sq_sub_one_le_spread hsum i
    refine abs_lt_of_sq_lt_sq ?_ (by norm_num)
    linarith
  exact
    { spread_lt := hd
      lt_x := fun i => by
        change 0.16 < x i
        linarith [(abs_lt.mp (hxi i)).1]
      x_lt := fun i => by
        change x i < 1.84
        linarith [(abs_lt.mp (hxi i)).2]
      Z₀_lt := by
        change (sixHarmonics u x).Z₀ < 0.16
        rw [b18]; exact r2
      w_lt := by
        change (sixHarmonics u x).w < 0.0236
        exact b10.trans_lt r3 }

end HarmonicMap
