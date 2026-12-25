module

public import HarmonicMap.Defs.LastRows

/-!
# The final collection of terms for the two last tests

`main.tex` lines 3960–4020: the diagonal terms of the two rows, and the passage from the sum of all
terms to the right-hand sides of (E.25a) and (E.25b). These are statements about real numbers.
-/

@[expose] public section

namespace HarmonicMap

variable {τ : ℝ} {x : Fin 7 → ℝ}

/-! ### The scalar diagonal bound (arithmetic part of II.D (d)) -/

section Diagonal

/-- Row I: the scalar diagonal bound (the arithmetic part of (d) in II.D). -/
theorem lastDiag_I {z T d e q W x₆ : ℝ}
    (hz : 0 < z) (hT : 0 ≤ T) (hTm : T ≤ 0.00407) (hd : 0 ≤ d) (he : 0 ≤ e) (hq : 0 ≤ q)
    (hW0 : 0 ≤ W) (hW : W ≤ 1 / 18 + 4 / 3 * e + 5 / 9 * q) (hx6 : 0.16 ≤ x₆) :
    0.425 * (T * ((113 / 18) / z + (203 / 18) * W + 161 / 36 + (1309 / 18) * e
        + (2240 / 81) * q) + (272 / 9) * 0.030 ^ 2 * d / z) + 6 * 0.425 * 0.030 * (1 - x₆) * W
      ≤ (2.669 * T + 0.01157 * d) / z + 0.00358 + 2.17 * T + 0.114 * q + 0.285 * e := by
  have hTz : 0 ≤ T / z := div_nonneg hT hz.le
  have hdz : 0 ≤ d / z := div_nonneg hd hz.le
  have hTW : T * W ≤ 1 / 18 * T + 4 / 3 * (T * e) + 5 / 9 * (T * q) := by
    nlinarith [mul_le_mul_of_nonneg_left hW hT]
  have hTe : T * e ≤ 0.00407 * e := mul_le_mul_of_nonneg_right hTm he
  have hTq : T * q ≤ 0.00407 * q := mul_le_mul_of_nonneg_right hTm hq
  have hxW : (1 - x₆) * W ≤ 0.84 * (1 / 18) + 0.84 * (4 / 3) * e + 0.84 * (5 / 9) * q := by
    have h1 : (1 - x₆) * W ≤ 0.84 * W :=
      mul_le_mul_of_nonneg_right (by linarith) hW0
    nlinarith [h1, mul_le_mul_of_nonneg_left hW (show (0:ℝ) ≤ 0.84 by norm_num)]
  calc 0.425 * (T * ((113 / 18) / z + (203 / 18) * W + 161 / 36 + (1309 / 18) * e
          + (2240 / 81) * q) + (272 / 9) * 0.030 ^ 2 * d / z) + 6 * 0.425 * 0.030 * (1 - x₆) * W
      = 0.425 * (113 / 18) * (T / z) + 0.425 * (272 / 9) * 0.030 ^ 2 * (d / z)
        + 0.425 * (203 / 18) * (T * W) + 0.425 * (161 / 36) * T + 0.425 * (1309 / 18) * (T * e)
        + 0.425 * (2240 / 81) * (T * q) + 6 * 0.425 * 0.030 * ((1 - x₆) * W) := by ring
    _ ≤ (2.669 * T + 0.01157 * d) / z + 0.00358 + 2.17 * T + 0.114 * q + 0.285 * e := by
        rw [show (2.669 * T + 0.01157 * d) / z = 2.669 * (T / z) + 0.01157 * (d / z) by ring]
        linarith [hTW, hTe, hTq, hxW, hTz, hdz, hT, he, hq]

/-- Row II: the scalar diagonal bound (the arithmetic part of (d) in II.D). -/
theorem lastDiag_II {z T d e q W x₆ : ℝ}
    (hz : 0 < z) (hT : 0 ≤ T) (hTm : T ≤ 0.0037) (hd : 0 ≤ d) (he : 0 ≤ e) (hq : 0 ≤ q)
    (hW0 : 0 ≤ W) (hW : W ≤ 1 / 18 + 4 / 3 * e + 5 / 9 * q) (hx6 : 0.307 ≤ x₆) :
    0.48 * (T * ((113 / 18) / z + (203 / 18) * W + 161 / 36 + (1309 / 18) * e
        + (2240 / 81) * q) + (272 / 9) * 0.0475 ^ 2 * d / z) + 6 * 0.48 * 0.0475 * (1 - x₆) * W
      ≤ (3.014 * T + 0.0328 * d) / z + 0.0053 + 2.45 * T + 0.114 * q + 0.285 * e := by
  have hTz : 0 ≤ T / z := div_nonneg hT hz.le
  have hdz : 0 ≤ d / z := div_nonneg hd hz.le
  have hTW : T * W ≤ 1 / 18 * T + 4 / 3 * (T * e) + 5 / 9 * (T * q) := by
    nlinarith [mul_le_mul_of_nonneg_left hW hT]
  have hTe : T * e ≤ 0.0037 * e := mul_le_mul_of_nonneg_right hTm he
  have hTq : T * q ≤ 0.0037 * q := mul_le_mul_of_nonneg_right hTm hq
  have hxW : (1 - x₆) * W ≤ 0.693 * (1 / 18) + 0.693 * (4 / 3) * e + 0.693 * (5 / 9) * q := by
    have h1 : (1 - x₆) * W ≤ 0.693 * W :=
      mul_le_mul_of_nonneg_right (by linarith) hW0
    nlinarith [h1, mul_le_mul_of_nonneg_left hW (show (0:ℝ) ≤ 0.693 by norm_num)]
  calc 0.48 * (T * ((113 / 18) / z + (203 / 18) * W + 161 / 36 + (1309 / 18) * e
          + (2240 / 81) * q) + (272 / 9) * 0.0475 ^ 2 * d / z) + 6 * 0.48 * 0.0475 * (1 - x₆) * W
      = 0.48 * (113 / 18) * (T / z) + 0.48 * (272 / 9) * 0.0475 ^ 2 * (d / z)
        + 0.48 * (203 / 18) * (T * W) + 0.48 * (161 / 36) * T + 0.48 * (1309 / 18) * (T * e)
        + 0.48 * (2240 / 81) * (T * q) + 6 * 0.48 * 0.0475 * ((1 - x₆) * W) := by ring
    _ ≤ (3.014 * T + 0.0328 * d) / z + 0.0053 + 2.45 * T + 0.114 * q + 0.285 * e := by
        rw [show (3.014 * T + 0.0328 * d) / z = 3.014 * (T / z) + 0.0328 * (d / z) by ring]
        linarith [hTW, hTe, hTq, hxW, hTz, hdz, hT, he, hq]

end Diagonal

/-! ### The two final collections -/

section Collection

/-- Row I: from the assembled inequality deduce `lastSumI ≤ 0`. -/
theorem lastSum_I_of_total {x : Fin 7 → ℝ} {z : ℝ} (hz : 0 < z) (hz' : z ≤ 0.16)
    (hd : 0 ≤ spread x) (hT0 : 0 ≤ correctionMass 0.030 x)
    (htm : correctionMass 0.030 x ≤ 0.00407)
    (h : 0.425 * (4 / (1 - 13 / 54 * z) - 2.898 - 0.576 / 27 * z) - 0.66
        + (0.852 + 0.308 * spreadGain x - 0.02 * z - 0.425 * (2.268 + 0.042 * z)) * (spread x / z)
        - 0.00275 + 0.425 * 0.030 * (7 + 13 * (spread x / z))
        + (0.1 * spread x * pairRatio x + 1.52 * (0.030 / 2.84) * spread x
            + 0.828 * correctionMass 0.030 x) / z
        - (2.669 * correctionMass 0.030 x + 0.01157 * spread x) / z - 0.00358
        - 2.17 * correctionMass 0.030 x ≤ 0) :
    lastSumI x z ≤ 0 := by
  rw [lastSumI]
  have hzne : z ≠ 0 := hz.ne'
  have h13 : (0:ℝ) < 1 - 13 / 54 * z := by nlinarith [hz']
  have h2407 : (0:ℝ) < 1 - 0.2407 * z := by nlinarith [hz']
  have hrecip : (1.7:ℝ) / (1 - 0.2407 * z) ≤ 0.425 * (4 / (1 - 13 / 54 * z)) := by
    have hle := one_div_le_one_div_of_le h13
      (by linarith [hz.le] : 1 - 13 / 54 * z ≤ 1 - 0.2407 * z)
    rw [show (0.425:ℝ) * (4 / (1 - 13 / 54 * z)) = 1.7 / (1 - 13 / 54 * z) by ring,
      show (1.7:ℝ) / (1 - 0.2407 * z) = 1.7 * (1 / (1 - 0.2407 * z)) by ring,
      show (1.7:ℝ) / (1 - 13 / 54 * z) = 1.7 * (1 / (1 - 13 / 54 * z)) by ring]
    exact mul_le_mul_of_nonneg_left hle (by norm_num)
  have hdz : 0 ≤ spread x / z := div_nonneg hd hz.le
  have hTz : 0 ≤ correctionMass 0.030 x / z := div_nonneg hT0 hz.le
  have b1 : (0.852 + 0.308 * spreadGain x - 0.02 * z - 0.425 * (2.268 + 0.042 * z))
      * (spread x / z)
      = -0.1119 * (spread x / z) + 0.308 * (spreadGain x * (spread x / z))
        - 0.03785 * spread x := by field_simp; ring
  have b2 : (0.1 * spread x * pairRatio x + 1.52 * (0.030 / 2.84) * spread x
        + 0.828 * correctionMass 0.030 x) / z
      = 0.1 * (pairRatio x * (spread x / z)) + 1.52 * (0.030 / 2.84) * (spread x / z)
        + 0.828 * (correctionMass 0.030 x / z) := by field_simp
  have b3 : (2.669 * correctionMass 0.030 x + 0.01157 * spread x) / z
      = 2.669 * (correctionMass 0.030 x / z) + 0.01157 * (spread x / z) := by field_simp
  have b4 : ((0.058 + 0.308 * spreadGain x + 0.10 * pairRatio x) * spread x
        - 1.842 * correctionMass 0.030 x) / z
      = 0.058 * (spread x / z) + 0.308 * (spreadGain x * (spread x / z))
        + 0.10 * (pairRatio x * (spread x / z)) - 1.842 * (correctionMass 0.030 x / z) := by
    field_simp
  rw [b1, b2, b3] at h
  rw [b4]
  set rG := (1.7:ℝ) / (1 - 0.2407 * z) with hrG
  set rH := (4:ℝ) / (1 - 13 / 54 * z) with hrH
  set A2 := spreadGain x * (spread x / z) with hA2
  set A3 := pairRatio x * (spread x / z) with hA3
  set A4 := correctionMass 0.030 x / z with hA4
  set A1 := spread x / z with hA1
  set T := correctionMass 0.030 x with hT
  set d := spread x with hdd
  linarith [h, hrecip, hdz, hTz, htm, hd, hz.le]

/-- Row II: from the assembled inequality deduce `lastSumII ≤ 0`. -/
theorem lastSum_II_of_total {x : Fin 7 → ℝ} {z : ℝ} (hz : 0 < z) (hz' : z ≤ 0.16)
    (hd : 0 ≤ spread x) (hT0 : 0 ≤ correctionMass 0.0475 x)
    (htm : correctionMass 0.0475 x ≤ 0.0037)
    (h : 0.48 * (4 / (1 - 13 / 54 * z) - 2.898 - 0.576 / 27 * z) - 0.66
        + (0.852 + 0.308 * spreadGain x - 0.02 * z - 0.48 * (2.268 + 0.042 * z)) * (spread x / z)
        - 0.0042 + 0.48 * 0.0475 * (7 + 13 * (spread x / z))
        + (0.1 * spread x * pairRatio x + 1.52 * (0.0475 / 2.693) * spread x
            + 0.828 * correctionMass 0.0475 x) / z
        - (3.014 * correctionMass 0.0475 x + 0.0328 * spread x) / z - 0.0053
        - 2.45 * correctionMass 0.0475 x ≤ 0) :
    lastSumII x z ≤ 0 := by
  rw [lastSumII]
  have hzne : z ≠ 0 := hz.ne'
  have h13 : (0:ℝ) < 1 - 13 / 54 * z := by nlinarith [hz']
  have h2407 : (0:ℝ) < 1 - 0.2407 * z := by nlinarith [hz']
  have hrecip : (1.92:ℝ) / (1 - 0.2407 * z) ≤ 0.48 * (4 / (1 - 13 / 54 * z)) := by
    have hle := one_div_le_one_div_of_le h13
      (by linarith [hz.le] : 1 - 13 / 54 * z ≤ 1 - 0.2407 * z)
    rw [show (0.48:ℝ) * (4 / (1 - 13 / 54 * z)) = 1.92 / (1 - 13 / 54 * z) by ring,
      show (1.92:ℝ) / (1 - 0.2407 * z) = 1.92 * (1 / (1 - 0.2407 * z)) by ring,
      show (1.92:ℝ) / (1 - 13 / 54 * z) = 1.92 * (1 / (1 - 13 / 54 * z)) by ring]
    exact mul_le_mul_of_nonneg_left hle (by norm_num)
  have hdz : 0 ≤ spread x / z := div_nonneg hd hz.le
  have hTz : 0 ≤ correctionMass 0.0475 x / z := div_nonneg hT0 hz.le
  have b1 : (0.852 + 0.308 * spreadGain x - 0.02 * z - 0.48 * (2.268 + 0.042 * z))
      * (spread x / z)
      = -0.23664 * (spread x / z) + 0.308 * (spreadGain x * (spread x / z))
        - 0.04016 * spread x := by field_simp; ring
  have b2 : (0.1 * spread x * pairRatio x + 1.52 * (0.0475 / 2.693) * spread x
        + 0.828 * correctionMass 0.0475 x) / z
      = 0.1 * (pairRatio x * (spread x / z)) + 1.52 * (0.0475 / 2.693) * (spread x / z)
        + 0.828 * (correctionMass 0.0475 x / z) := by field_simp
  have b3 : (3.014 * correctionMass 0.0475 x + 0.0328 * spread x) / z
      = 3.014 * (correctionMass 0.0475 x / z) + 0.0328 * (spread x / z) := by field_simp
  have b4 : ((0.0536 + 0.308 * spreadGain x + 0.10 * pairRatio x) * spread x
        - 2.186 * correctionMass 0.0475 x) / z
      = 0.0536 * (spread x / z) + 0.308 * (spreadGain x * (spread x / z))
        + 0.10 * (pairRatio x * (spread x / z)) - 2.186 * (correctionMass 0.0475 x / z) := by
    field_simp
  rw [b1, b2, b3] at h
  rw [b4]
  set rG := (1.92:ℝ) / (1 - 0.2407 * z) with hrG
  set rH := (4:ℝ) / (1 - 13 / 54 * z) with hrH
  set A2 := spreadGain x * (spread x / z) with hA2
  set A3 := pairRatio x * (spread x / z) with hA3
  set A4 := correctionMass 0.0475 x / z with hA4
  set A1 := spread x / z with hA1
  set T := correctionMass 0.0475 x with hT
  set d := spread x with hdd
  linarith [h, hrecip, hdz, hTz, htm, hd, hz.le]

end Collection

end HarmonicMap
