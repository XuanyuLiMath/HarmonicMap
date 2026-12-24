module

public import P2.StressDiagonal
public import P2.StressScalar
public import P2.StressFrame
public import P2.EvenSums
public import P2.Comparison
public import HarmonicMap.SixSphere.ThirdHarmonic

/-!
# The gains of the diagonal correction

`main.tex` lines 2007–2098. The terms of the core inequality that are linear in the correction
exceed its square, and the inequality (E.TC) for the third harmonic gives a reserve proportional to
the smallest `x_i`.
-/

open MeasureTheory Metric
open scoped RealInnerProductSpace

@[expose] public section

namespace HarmonicMap

/-- `ℝ^{n+1}`, the ambient space of `S^n`. -/
local notation "𝔼 " n:max => EuclideanSpace ℝ (Fin (n + 1))

variable {k : ℕ} {u : (𝔼 6) → 𝔼 k} {e : OrthonormalBasis (Fin 7) ℝ (EuclideanSpace ℝ (Fin 7))}
  {x : Fin 7 → ℝ}

/-- The gain of the correction as an inequality between real numbers (`main.tex` lines 2062–2075).
Here `η = .08 δ`, `T_p = ∑ x_i p_i²`, `Q = ∑ (x_i p_i)²`, `dS` is the square of the correction and
`wz = w / z`. -/
theorem stress_gain_scalar {δ η z w e q m s t d dS Tp Q x6 wz : ℝ} (hη : η = 0.08 * δ)
    (hδ0 : 0 ≤ δ) (hδ : δ ≤ 0.16) (hs : 0.9557 ≤ s) (ht : t = s * z) (hz : 0 < z)
    (hd : d = z * m) (hm : 0 ≤ m) (hw : 0 ≤ w) (he : 0 ≤ e) (hq : 0 ≤ q) (hx6 : 0 ≤ x6)
    (hwz0 : 0 ≤ wz) (hwz : wz ≤ 1 / 18 + 5 / 9 * q + 4 / 3 * e) (hdS : dS ≤ 12 * Tp + 6.2 * Q)
    (hTp : Tp ≤ 0.56 * η * d) (hQ : Q = 7 * η ^ 2 * d) :
    δ * (0.71 + 0.65 * m) - (0.048 * q + 0.1148 * e)
      ≤ η * (2607 / 280 * (1 + (1 + w) * m) + 6.72 * (m - (1 - x6) * wz)) - dS / t := by
  have hη0 : 0 ≤ η := by rw [hη]; linarith
  have hη1 : η ≤ 0.0128 := by rw [hη]; linarith
  have ht0 : 0 < t := by rw [ht]; exact mul_pos (by linarith) hz
  have hηm : 0 ≤ η * m := mul_nonneg hη0 hm
  have hd0 : 0 ≤ d := hd ▸ mul_nonneg hz.le hm
  -- the square of the correction
  have h1 : dS / t ≤ 7.6132 * (η * m) := by
    rw [div_le_iff₀ ht0]
    have h2 : dS ≤ 7.27552 * (η * d) := by
      rw [hQ] at hdS
      have h3 : η ^ 2 * d ≤ 0.0128 * (η * d) := by
        have := mul_nonneg (mul_nonneg hη0 hd0) (by linarith : (0 : ℝ) ≤ 0.0128 - η)
        linarith
      linarith
    have h4 : 7.6132 * (η * m) * t = 7.6132 * s * (η * d) := by rw [ht, hd]; ring
    rw [h4]
    have h5 : 0 ≤ (7.6132 * s - 7.27552) * (η * d) :=
      mul_nonneg (by linarith) (mul_nonneg hη0 hd0)
    linarith
  have h2 : η * ((1 - x6) * wz) ≤ η * (1 / 18) + 0.0128 * (5 / 9 * q + 4 / 3 * e) := by
    have h3 : η * wz ≤ η * (1 / 18 + 5 / 9 * q + 4 / 3 * e) := mul_le_mul_of_nonneg_left hwz hη0
    have h4 : 0 ≤ η * (x6 * wz) := mul_nonneg hη0 (mul_nonneg hx6 hwz0)
    have h5 : 0 ≤ (0.0128 - η) * (5 / 9 * q + 4 / 3 * e) :=
      mul_nonneg (by linarith) (by linarith)
    linarith
  have h3 : 0 ≤ η * (w * m) := mul_nonneg hη0 (mul_nonneg hw hm)
  have h4 : δ = 12.5 * η := by rw [hη]; ring
  rw [h4]
  linarith

/-- The mass of degree two is at most `1 - s - B`. -/
theorem degreeMass_two_le (hu : IsSmoothLink 6 k u) :
    degreeMass u 2 ≤ 1 - firstHarmonicMass u - ‖sphereAverage u‖ ^ 2 := by
  obtain ⟨h1, -, h3, h4, h5⟩ := degreeMass_sums hu
  have h6 := sum_le_hasSum (Finset.range 3) (fun j _ => h5 j) h1
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add, h3, h4] at h6
  linarith

/-- The gap `8 (1 - B - s) ≤ t + 6 B`. -/
theorem energy_gap (hu : IsSmoothLink 6 k u) :
    8 * (1 - (sixHarmonics u x).B - (sixHarmonics u x).s)
      ≤ (sixHarmonics u x).t + 6 * (sixHarmonics u x).B := by
  have h := (energy_splitting hu).2.1
  change 8 * (1 - ‖sphereAverage u‖ ^ 2 - firstHarmonicMass u)
    ≤ (linkEnergy u - 6) + 6 * ‖sphereAverage u‖ ^ 2
  linarith

/-- `w / z ≤ 1/18 + (5/9) q_2 + (4/3) e_*` (`main.tex` lines 1376–1382). -/
theorem quotient_le (hu : IsSmoothLink 6 k u) (hs : 0 < firstHarmonicMass u)
    (ht : 6 < linkEnergy u) :
    (sixHarmonics u x).w / (sixHarmonics u x).z
      ≤ 1 / 18 + 5 / 9 * (sixHarmonics u x).q 2 + 4 / 3 * (sixHarmonics u x).eStar := by
  obtain ⟨h1, -, -, h4, h5⟩ := even_degree_identity (x := x) hu hs ht
  have h6 : 0 ≤ ∑' i : ℕ, (sphericalEigenvalue 6 (2 * i + 4) - 24)
      * (sixHarmonics u x).q (2 * i + 4) := tsum_nonneg fun i => by
    refine mul_nonneg ?_ (h4 _)
    rw [sphericalEigenvalue]
    push_cast
    nlinarith [(Nat.cast_nonneg i : (0 : ℝ) ≤ i)]
  linarith

/-- The gain of the diagonal correction in the core inequality (`main.tex` lines 2062–2075). -/
theorem stress_gain (hu : IsSmoothLink 6 k u) (hharm : IsHarmonicMapOn (homExt u) (sphere 0 1))
    (hF : IsSingularFrame u e x) (h1 : (sixScalars u x).InitialBounds)
    (h13 : (sixScalars u x).ReducedBounds) {β : ℝ} (hβ : 0 ≤ β) :
    β * (min (x 6) 0.16 * (0.71 + 0.65 * (sixHarmonics u x).m))
        - β * (0.048 * (sixHarmonics u x).q 2 + 0.1148 * (sixHarmonics u x).eStar)
      ≤ β * (5.25 * ((stressTest x).r - 1) * oddReserve u e (stressTest x)
          - diagSquare u e x (stressTest x)) / (linkEnergy u - 6)
        + β * (0.08 * min (x 6) 0.16) * (5 * (stressTest x).ρ
            * (1 + (1 + (sixHarmonics u x).w) * (sixHarmonics u x).m)
          + 2 * (stressTest x).a * ((stressTest x).r - 1) * ((sixHarmonics u x).m
            - (1 - x 6) * ((sixHarmonics u x).w / (sixHarmonics u x).z))) := by
  obtain ⟨hs, ht, -⟩ := initial_scalars h1
  have ht6 : 6 < linkEnergy u := by linarith
  obtain ⟨b1, b2, b3, b4, b5, -, -, -, b9, -, -, b12, -, -, -, -, -, -, b19, b20⟩ :=
    stress_scalar_bounds (D := sixHarmonics u x) h1 h13 (energy_gap hu)
  have b3' : 0.9557 ≤ firstHarmonicMass u := b3
  have b4' : firstHarmonicMass u ≤ 1 := b4
  have b19' : spread x = (sixHarmonics u x).z * (sixHarmonics u x).m := b19
  have hX : x 0 < 1.95 := h13.X_lt
  have hd : spread x < 0.20 := h13.spread_lt
  have hx : ∀ i, 0 ≤ x i := h1.x_nonneg
  have hsum : ∑ i, x i = 7 := h1.sum_x
  have ha : Antitone x := hF.antitone
  obtain ⟨hδ0, hδ1, -⟩ := stress_axis hx ha hX rfl
  obtain ⟨p1, p2, p3, -⟩ := stress_sums hx ha hsum hX rfl hd.le
  have hB : ‖sphereAverage u‖ ^ 2 ≤ 0.0036 := by
    have h2 : ‖sphereAverage u‖ ^ 2 / firstHarmonicMass u < 0.0036 := h13.mean_lt
    rw [div_lt_iff₀ hs] at h2
    linarith
  have hB0 : 0 ≤ ‖sphereAverage u‖ ^ 2 := sq_nonneg _
  have htz : linkEnergy u - 6 = firstHarmonicMass u * (sixHarmonics u x).z :=
    (mul_div_cancel₀ _ hs.ne').symm
  have hn2 := degreeMass_two_le hu
  have b12' : linkEnergy u - 6 ≤ (sixHarmonics u x).z := b12
  have hdS := diagSquare_stressTest_le hu hharm hF hs p1 hx b4' b3' (by linarith) hB
    (by linarith)
  have hq : 0 ≤ (sixHarmonics u x).q 2 := (even_degree_identity (x := x) hu hs ht6).2.2.2.1 2
  have key := stress_gain_scalar rfl hδ0 hδ1 b3' htz b1 b19' b20 b9 b5 hq (hx 6)
    (div_nonneg b9 b1.le) (quotient_le hu hs ht6) hdS (p2.trans (le_of_eq (by ring))) p3
  have hodd : 0 ≤ 5.25 * ((stressTest x).r - 1) * oddReserve u e (stressTest x)
      / (linkEnergy u - 6) := by
    have h2 : (0 : ℝ) ≤ 5.25 * ((stressTest x).r - 1) := by norm_num [stressTest]
    exact div_nonneg (mul_nonneg h2 (oddReserve_nonneg u e _)) ht.le
  have hρ : 5 * (stressTest x).ρ = 2607 / 280 := by
    rw [TestCoeffs.ρ]; norm_num [stressTest]
  have har : 2 * (stressTest x).a * ((stressTest x).r - 1) = 6.72 := by norm_num [stressTest]
  rw [hρ, har]
  have h3 := mul_le_mul_of_nonneg_left (add_le_add key hodd) hβ
  refine le_trans (le_of_eq ?_) (h3.trans (le_of_eq ?_))
  · ring
  · ring

/-- The reserve of the inequality for the third harmonic (`main.tex` lines 2077–2098). -/
theorem stressSum_le (hu : IsSmoothLink 6 k u) (hharm : IsHarmonicMapOn (homExt u) (sphere 0 1))
    (hF : IsSingularFrame u e x) (h1 : (sixScalars u x).InitialBounds)
    (h13 : (sixScalars u x).ReducedBounds) :
    stressSum (sixHarmonics u x) ≤ -(0.11 * min (x 6) 0.16 * (sixHarmonics u x).m) := by
  obtain ⟨hs, ht, -⟩ := initial_scalars h1
  have ht6 : 6 < linkEnergy u := by linarith
  have h := third_harmonic_inequality hu hharm hF hs ht6
  have hX : x 0 < 1.95 := h13.X_lt
  have hd : spread x < 0.20 := h13.spread_lt
  have hx : ∀ i, 0 ≤ x i := h1.x_nonneg
  have hsum : ∑ i, x i = 7 := h1.sum_x
  obtain ⟨hδ0, hδ1, -⟩ := stress_axis hx hF.antitone hX rfl
  have hd0 : 0 ≤ spread x := div_nonneg (Finset.sum_nonneg fun i _ => sq_nonneg _) (by norm_num)
  have hz : 0 < (sixHarmonics u x).z := div_pos ht hs
  have hm : (sixHarmonics u x).m = spread x / (sixHarmonics u x).z := rfl
  have hm0 : 0 ≤ (sixHarmonics u x).m := hm ▸ div_nonneg hd0 hz.le
  have e1 : stressSum (sixHarmonics u x) + 0.308 * (sixHarmonics u x).m
      * (3 - 2 * spreadGain x) ^ 2 / 3
        * pairAverage x (fun a b => a * b / ((a + 2 * b) * (b + 2 * a))) ≤ 0 := h
  have h2 : 0.11 * min (x 6) 0.16 * (sixHarmonics u x).m ≤ 0.308 * (sixHarmonics u x).m
      * (3 - 2 * spreadGain x) ^ 2 / 3
        * pairAverage x (fun a b => a * b / ((a + 2 * b) * (b + 2 * a))) := by
    by_cases h0 : spread x = 0
    · rw [hm, h0]; simp
    · have h3 := stress_pair hx hF.antitone hsum hX rfl h0
      have h4 : spreadGain x ≤ 0.3089 := by
        rw [spreadGain, div_le_iff₀ (by linarith)]
        linarith
      have h5 : 5.67 ≤ (3 - 2 * spreadGain x) ^ 2 := by nlinarith
      have h6 : 0 ≤ pairAverage x (fun a b => a * b / ((a + 2 * b) * (b + 2 * a))) :=
        le_trans (by positivity) h3
      calc 0.11 * min (x 6) 0.16 * (sixHarmonics u x).m
          ≤ 0.308 * (sixHarmonics u x).m * 5.67 / 3 * (0.195 * min (x 6) 0.16) := by
            have := mul_nonneg hδ0 hm0
            linarith
        _ ≤ 0.308 * (sixHarmonics u x).m * 5.67 / 3
              * pairAverage x (fun a b => a * b / ((a + 2 * b) * (b + 2 * a))) :=
            mul_le_mul_of_nonneg_left h3 (by positivity)
        _ ≤ _ := by
            refine mul_le_mul_of_nonneg_right ?_ h6
            refine div_le_div_of_nonneg_right ?_ (by norm_num)
            exact mul_le_mul_of_nonneg_left h5 (by positivity)
  linarith

end HarmonicMap
