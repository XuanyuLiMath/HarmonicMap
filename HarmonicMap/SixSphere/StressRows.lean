module

public import HarmonicMap.Defs.StressCore

/-!
# The two final real inequalities of the eight-column test

`main.tex` lines 2270–2288. These are statements about real numbers only, the end of the
comparison for the two rows. `stress_row_one` is the first row (`β = .28`): the comparison is
contradictory when `d ≥ .1176`. `stress_row_two` is the second row (`β = .39`, `δ = .16`): the
comparison forces `z < .156`, `Z₀ = z + 6 z e_* < .16` and `z/8 + 1.75 z e_* < .0236`.
-/

@[expose] public section

namespace HarmonicMap

/-- The first row: the comparison with `β = .28` excludes `.1176 ≤ d ≤ .20`. -/
theorem stress_row_one {z δ d m A : ℝ} (hz0 : 0 < z) (hz : z ≤ 0.32) (hδ0 : 0 ≤ δ)
    (hδ : δ ≤ 0.16) (hLd : (1 - δ) ^ 2 / 6 ≤ d) (hd176 : 0.1176 ≤ d) (hd : d ≤ 0.20)
    (hm : m = d / z) (hA : A = 21 * d / (9 + 23 * d))
    (hstar : 0.28 * (1.7131 + 1.493 * z - 0.04752 / z) - 0.66
        + (0.852 + 0.308 * A - 0.02 * z - 0.28 * (2.539176 + 0.958632 * z / 18)) * m
        + 0.28 * δ * (0.71 + 0.65 * m) + 0.11 * δ * m ≤ 0) : False := by
  have hd0 : (0 : ℝ) ≤ d := by linarith
  have h923 : (0 : ℝ) < 9 + 23 * d := by linarith
  have hA309 : 0.0237 + 0.35 * d ≤ 0.308 * A := by
    have hval : 0.308 * A = 6.468 * d / (9 + 23 * d) := by rw [hA]; ring
    rw [hval, le_div_iff₀ h923]
    nlinarith [mul_nonneg (show (0 : ℝ) ≤ d - 0.1176 by linarith)
      (show (0 : ℝ) ≤ 0.2 - d by linarith)]
  have hstarz : 0.28 * (1.7131 * z + 1.493 * z ^ 2 - 0.04752) - 0.66 * z
      + (0.852 + 0.308 * A - 0.02 * z - 0.28 * (2.539176 + 0.958632 * z / 18)) * d
      + 0.28 * δ * (0.71 * z + 0.65 * d) + 0.11 * δ * d ≤ 0 := by
    have h := mul_le_mul_of_nonneg_left hstar hz0.le
    rw [mul_zero] at h
    have heq : z * (0.28 * (1.7131 + 1.493 * z - 0.04752 / z) - 0.66
        + (0.852 + 0.308 * A - 0.02 * z - 0.28 * (2.539176 + 0.958632 * z / 18)) * m
        + 0.28 * δ * (0.71 + 0.65 * m) + 0.11 * δ * m)
      = 0.28 * (1.7131 * z + 1.493 * z ^ 2 - 0.04752) - 0.66 * z
        + (0.852 + 0.308 * A - 0.02 * z - 0.28 * (2.539176 + 0.958632 * z / 18)) * d
        + 0.28 * δ * (0.71 * z + 0.65 * d) + 0.11 * δ * d := by
      rw [hm]; field_simp
    rw [heq] at h; exact h
  -- degree-four positivity, proven before abstracting L
  have hpos : 0 < 1.67216 * (0.16473072 * ((1 - δ) ^ 2 / 6) + 0.35 * ((1 - δ) ^ 2 / 6) ^ 2
      + 0.292 * δ * ((1 - δ) ^ 2 / 6) - 0.0133056) - (0.187315 - 0.1988 * δ) ^ 2 := by
    have key : 1.67216 * (0.16473072 * ((1 - δ) ^ 2 / 6) + 0.35 * ((1 - δ) ^ 2 / 6) ^ 2
          + 0.292 * δ * ((1 - δ) ^ 2 / 6) - 0.0133056) - (0.187315 - 0.1988 * δ) ^ 2
        = 217370846219 / 45000000000000 - 1395357229 / 1406250000000 * δ
          - 4595806761 / 78125000000 * δ ^ 2 + 114961 / 7031250 * δ ^ 3
          + 73157 / 4500000 * δ ^ 4 := by ring
    rw [key]
    have hδ2 : δ ^ 2 ≤ 0.0256 := by nlinarith [hδ, hδ0]
    linarith [hδ, hδ2, pow_nonneg hδ0 3, pow_nonneg hδ0 4]
  set L := (1 - δ) ^ 2 / 6 with hLdef
  have hL0 : (0 : ℝ) ≤ L := by rw [hLdef]; positivity
  -- replace 0.308 A by its lower bound 0.0237 + 0.35 d
  have step1 : 0.41804 * z ^ 2 + (-0.180332 + 0.1988 * δ) * z - 0.0133056
      + (0.16473072 + 0.35 * d + 0.292 * δ - (0.02 + 0.28 * 0.958632 / 18) * z) * d ≤ 0 := by
    have hprod : (0 : ℝ) ≤ (0.308 * A - (0.0237 + 0.35 * d)) * d :=
      mul_nonneg (by linarith [hA309]) hd0
    have hid : 0.41804 * z ^ 2 + (-0.180332 + 0.1988 * δ) * z - 0.0133056
        + (0.16473072 + 0.35 * d + 0.292 * δ - (0.02 + 0.28 * 0.958632 / 18) * z) * d
        = (0.28 * (1.7131 * z + 1.493 * z ^ 2 - 0.04752) - 0.66 * z
          + (0.852 + 0.308 * A - 0.02 * z - 0.28 * (2.539176 + 0.958632 * z / 18)) * d
          + 0.28 * δ * (0.71 * z + 0.65 * d) + 0.11 * δ * d)
          - (0.308 * A - (0.0237 + 0.35 * d)) * d := by ring
    rw [hid]; linarith [hstarz, hprod]
  -- replace the pure-d part by its value at d = L (using d ≥ L)
  have step2 : 0.41804 * z ^ 2 + (-0.180332 + 0.1988 * δ) * z
      - (0.02 + 0.28 * 0.958632 / 18) * z * d
      + (0.16473072 * L + 0.35 * L ^ 2 + 0.292 * δ * L - 0.0133056) ≤ 0 := by
    have hprod : (0 : ℝ) ≤ (d - L) * (0.16473072 + 0.35 * (d + L) + 0.292 * δ) :=
      mul_nonneg (by linarith [hLd]) (by linarith [hL0, hd0, hδ0])
    have hid : 0.41804 * z ^ 2 + (-0.180332 + 0.1988 * δ) * z
        - (0.02 + 0.28 * 0.958632 / 18) * z * d
        + (0.16473072 * L + 0.35 * L ^ 2 + 0.292 * δ * L - 0.0133056)
        = (0.41804 * z ^ 2 + (-0.180332 + 0.1988 * δ) * z - 0.0133056
          + (0.16473072 + 0.35 * d + 0.292 * δ - (0.02 + 0.28 * 0.958632 / 18) * z) * d)
          - (d - L) * (0.16473072 + 0.35 * (d + L) + 0.292 * δ) := by ring
    rw [hid]; linarith [step1, hprod]
  -- replace the z-coefficient by -(0.187315 - 0.1988 δ) (using d ≤ 0.2, z ≥ 0)
  have step3 : 0.41804 * z ^ 2 - (0.187315 - 0.1988 * δ) * z
      + (0.16473072 * L + 0.35 * L ^ 2 + 0.292 * δ * L - 0.0133056) ≤ 0 := by
    have hprod : (0 : ℝ) ≤ (0.006983 - (0.02 + 0.28 * 0.958632 / 18) * d) * z :=
      mul_nonneg (by linarith) hz0.le
    have hid : 0.41804 * z ^ 2 - (0.187315 - 0.1988 * δ) * z
        + (0.16473072 * L + 0.35 * L ^ 2 + 0.292 * δ * L - 0.0133056)
        = (0.41804 * z ^ 2 + (-0.180332 + 0.1988 * δ) * z
          - (0.02 + 0.28 * 0.958632 / 18) * z * d
          + (0.16473072 * L + 0.35 * L ^ 2 + 0.292 * δ * L - 0.0133056))
          - (0.006983 - (0.02 + 0.28 * 0.958632 / 18) * d) * z := by ring
    rw [hid]; linarith [step2, hprod]
  -- complete the square in z (discriminant form)
  have step4 : 1.67216 * (0.16473072 * L + 0.35 * L ^ 2 + 0.292 * δ * L - 0.0133056)
      - (0.187315 - 0.1988 * δ) ^ 2 ≤ 0 := by
    have hid : 1.67216 * (0.16473072 * L + 0.35 * L ^ 2 + 0.292 * δ * L - 0.0133056)
        - (0.187315 - 0.1988 * δ) ^ 2
        = 1.67216 * (0.41804 * z ^ 2 - (0.187315 - 0.1988 * δ) * z
            + (0.16473072 * L + 0.35 * L ^ 2 + 0.292 * δ * L - 0.0133056))
          - (0.83608 * z - (0.187315 - 0.1988 * δ)) ^ 2 := by ring
    rw [hid]; linarith [step3, sq_nonneg (0.83608 * z - (0.187315 - 0.1988 * δ))]
  linarith [step4, hpos]

/-- The second row: the comparison with `β = .39` bounds `z`, `Z₀` and `w`. -/
theorem stress_row_two {z e d m A : ℝ} (hz0 : 0 < z) (hz : z ≤ 0.32) (he0 : 0 ≤ e)
    (hd0 : 0 ≤ d) (hd : d < 0.1176) (hm : m = d / z) (hA : A = 21 * d / (9 + 23 * d))
    (hstar : 0.39 * (1.7131 + 1.493 * z - 0.04752 / z) - 0.66
        + (0.852 + 0.308 * A - 0.02 * z - 0.39 * (2.539176 + 0.958632 * z / 18)) * m
        + 0.39 * 0.16 * (0.71 + 0.65 * m) + 0.11 * 0.16 * m + 4 * e ≤ 0) :
    z < 0.156 ∧ z + 6 * (z * e) < 0.16 ∧ z / 8 + 1.75 * (z * e) < 0.0236 := by
  have hze0 : (0 : ℝ) ≤ z * e := mul_nonneg hz0.le he0
  have h923 : (0 : ℝ) < 9 + 23 * d := by linarith
  have hstarz : 0.39 * (1.7131 * z + 1.493 * z ^ 2 - 0.04752) - 0.66 * z
      + (0.852 + 0.308 * A - 0.02 * z - 0.39 * (2.539176 + 0.958632 * z / 18)) * d
      + 0.39 * 0.16 * (0.71 * z + 0.65 * d) + 0.11 * 0.16 * d + 4 * (z * e) ≤ 0 := by
    have h := mul_le_mul_of_nonneg_left hstar hz0.le
    rw [mul_zero] at h
    have heq : z * (0.39 * (1.7131 + 1.493 * z - 0.04752 / z) - 0.66
        + (0.852 + 0.308 * A - 0.02 * z - 0.39 * (2.539176 + 0.958632 * z / 18)) * m
        + 0.39 * 0.16 * (0.71 + 0.65 * m) + 0.11 * 0.16 * m + 4 * e)
      = 0.39 * (1.7131 * z + 1.493 * z ^ 2 - 0.04752) - 0.66 * z
        + (0.852 + 0.308 * A - 0.02 * z - 0.39 * (2.539176 + 0.958632 * z / 18)) * d
        + 0.39 * 0.16 * (0.71 * z + 0.65 * d) + 0.11 * 0.16 * d + 4 * (z * e) := by
      rw [hm]; field_simp
    rw [heq] at h; exact h
  -- replace 0.308 A d by its lower bound 0.55 d^2
  have hAd : 0.55 * d ^ 2 ≤ 0.308 * A * d := by
    have hval : 0.308 * A * d = 6.468 * d ^ 2 / (9 + 23 * d) := by rw [hA]; ring
    rw [hval, le_div_iff₀ h923]
    nlinarith [mul_nonneg (sq_nonneg d) (show (0 : ℝ) ≤ 1.518 - 12.65 * d by linarith)]
  have hPb : 0.39 * (1.7131 * z + 1.493 * z ^ 2 - 0.04752) - 0.66 * z
      + (0.852 - 0.02 * z - 0.39 * (2.539176 + 0.958632 * z / 18)) * d + 0.55 * d ^ 2
      + 0.39 * 0.16 * (0.71 * z + 0.65 * d) + 0.11 * 0.16 * d + 4 * (z * e) ≤ 0 := by
    have hid : 0.39 * (1.7131 * z + 1.493 * z ^ 2 - 0.04752) - 0.66 * z
        + (0.852 - 0.02 * z - 0.39 * (2.539176 + 0.958632 * z / 18)) * d + 0.55 * d ^ 2
        + 0.39 * 0.16 * (0.71 * z + 0.65 * d) + 0.11 * 0.16 * d + 4 * (z * e)
        = (0.39 * (1.7131 * z + 1.493 * z ^ 2 - 0.04752) - 0.66 * z
          + (0.852 + 0.308 * A - 0.02 * z - 0.39 * (2.539176 + 0.958632 * z / 18)) * d
          + 0.39 * 0.16 * (0.71 * z + 0.65 * d) + 0.11 * 0.16 * d + 4 * (z * e))
          - (0.308 * A * d - 0.55 * d ^ 2) := by ring
    rw [hid]; linarith [hstarz, hAd]
  -- the consolidated inequality (*)
  have hstarStar : 0.58227 * z ^ 2 + 0.0476 * z + 4 * (z * e) ≤ 0.02146 := by
    nlinarith [hPb, mul_nonneg hz0.le (show (0 : ℝ) ≤ 0.1176 - d by linarith),
      sq_nonneg (d - 0.0728), hz0.le, hd, hd0]
  -- goal 1
  have hz156 : z < 0.156 := by
    by_contra hcon
    rw [not_lt] at hcon
    nlinarith [hstarStar, mul_nonneg hz0.le (show (0 : ℝ) ≤ z - 0.156 by linarith), hze0]
  -- goals 2 and 3
  refine ⟨hz156, ?_, ?_⟩
  · nlinarith [hstarStar, hz156, hze0, sq_nonneg (z - 0.156)]
  · nlinarith [hstarStar, hz156, hze0, sq_nonneg (z - 0.156)]

end HarmonicMap
