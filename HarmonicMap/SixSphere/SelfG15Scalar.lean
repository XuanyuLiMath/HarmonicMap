module

public import Mathlib.Analysis.Real.Sqrt
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-!
# Two displacement inequalities and their sum

III.1.24, `main.tex` lines 9754–9832. At the symmetric six-axis
configuration take the exact tangent of the rational gain. Keep the
quadratic mass as a factor so no lower bound on θ is needed when it vanishes.
-/

public section

namespace HarmonicMap

private theorem fifteen_tangent {d : ℝ} (hd : 0 ≤ d) :
    0.0129 + (0.084 * (131 / 77) - 0.0066) * (d - 1 / 6) ≤
      (0.308 * (21 * d / (9 + 23 * d)) - 0.0066) * d := by
  rw [sub_mul _ _ d, ← mul_div_assoc (0.308 : ℝ), div_mul_eq_mul_div _ _ d,
    le_sub_iff_add_le,
    le_div_iff₀ (by linarith only [hd])]
  linarith only [sq_nonneg (d - 1 / 6)]

private theorem fifteen_angle {q v ℓ z θ : ℝ} (hq : 0 ≤ q) (hv : 0 ≤ v)
    (hl : 0 ≤ ℓ) (hθ : q ≠ 0 → 1 / 6 + 0.78 * ℓ - 0.316 * v ≤ θ) :
    (1.20 - 0.80 * z - 1.154 * Real.sqrt v - 0.98 * v + 2.41 * ℓ) * q ≤
      (0.83 - 0.28 * Real.sqrt (v / 0.059) + 3.1 * (θ - 0.147) +
        0.80 * (0.388 - z)) * q := by
  rcases hq.eq_or_lt with h | h
  · rw [← h, mul_zero, mul_zero]
  have hroot : 0.28 * Real.sqrt (v / 0.059) ≤ 1.154 * Real.sqrt v := by
    apply le_of_sq_le_sq _ (by positivity)
    rw [mul_pow, mul_pow, Real.sq_sqrt hv, Real.sq_sqrt (by positivity),
      ← mul_div_assoc, div_le_iff₀ (by norm_num)]
    linarith only [hv]
  apply mul_le_mul_of_nonneg_right _ hq
  linarith only [hθ h.ne', hv, hl, hroot]

/-- The first displacement inequality (G15a), including the case of zero quadratic mass. -/
theorem self_g_fifteen_a {z d v ℓ θ q U E r : ℝ} (hz : 0 < z) (hz' : z ≤ 0.388)
    (hd : 0 ≤ d) (hl : 0 ≤ ℓ) (hl' : ℓ ≤ 0.10)
    (hv : v = d - (1 - ℓ) ^ 2 / 6) (hv₀ : 0 ≤ v) (hq : 0 ≤ q)
    (hθ : q ≠ 0 → 1 / 6 + 0.78 * ℓ - 0.316 * v ≤ θ)
    (hj : 1.60 / (1 - 0.2407 * z) - 1.8731 - 0.00771 * z - 0.0374 * d - 0.090 * v +
      ((0.308 * (21 * d / (9 + 23 * d)) - 0.0066) * d + 0.421 * v + 0.077 * ℓ) / z +
      ((0.83 - 0.28 * Real.sqrt (v / 0.059) + 3.1 * (θ - 0.147) +
        0.80 * (0.388 - z)) * q + 0.80 * U + 3.2 * E + 0.10 * r) ≤ 0) :
    0.507 * v + 0.0315 * ℓ +
      (1.20 - 0.80 * z - 1.154 * Real.sqrt v - 0.98 * v + 2.41 * ℓ) * (z * q) +
      0.80 * (z * U) + 3.2 * (z * E) + 0.10 * z * r ≤
      (1.87934 + 0.00771 * z - 1.60 / (1 - 0.2407 * z)) * z - 0.0129 := by
  have htan : 0.0129 + 0.13630 * v - 0.13632 / 3 * ℓ ≤
      (0.308 * (21 * d / (9 + 23 * d)) - 0.0066) * d := by
    linarith only [fifteen_tangent hd, hv, hv₀, hl, sq_nonneg ℓ]
  have hdz : d * z ≤ (1 / 6 + v) * z := by
    apply mul_le_mul_of_nonneg_right _ hz.le
    linarith only [hv, hl, mul_nonneg hl (sub_nonneg.mpr hl')]
  have h := mul_le_mul_of_nonneg_right hj hz.le
  rw [add_mul, add_mul, div_mul_cancel₀ _ hz.ne', zero_mul] at h
  linarith only [h, mul_le_mul_of_nonneg_right (fifteen_angle (z := z) hq hv₀ hl hθ) hz.le,
    hdz, htan, mul_le_mul_of_nonneg_right hz' hv₀, hz, hl, hv₀]

/-- The second displacement inequality (G15b). -/
theorem self_g_fifteen_b {z d v ℓ R q U E r : ℝ} (hz : 0 < z) (hz' : z ≤ 0.388)
    (hd : 0 ≤ d) (hl : 0 ≤ ℓ) (hl' : ℓ ≤ 0.10)
    (hv : v = d - (1 - ℓ) ^ 2 / 6) (hv₀ : 0 ≤ v)
    (hR : 0.72 * v + 0.392 * ℓ ≤ d * R)
    (hj : 2.72 / (1 - 0.2407 * z) - 2.6652 - 0.0141 * z - 0.0489 * d +
      (-0.6605 + 0.308 * (21 * d / (9 + 23 * d)) + 0.098 * R) * d / z +
      0.70 * r + 0.5 * q + 2 * U + 3.7 * E ≤ 0) :
    -0.467 * v + 0.202 * ℓ + 0.50 * (z * q) + 2 * (z * U) + 3.7 * (z * E) +
      0.70 * z * r ≤ (2.67335 + 0.0141 * z - 2.72 / (1 - 0.2407 * z)) * z + 0.096084 := by
  have htan : -0.096084 - 0.51760 * v + 0.202 * ℓ + 0.098 * 0.72 * v ≤
      (-0.6605 + 0.308 * (21 * d / (9 + 23 * d)) + 0.098 * R) * d := by
    linarith only [fifteen_tangent hd, hv, hv₀, hl, hR, mul_nonneg hl (sub_nonneg.mpr hl')]
  have hdz : d * z ≤ (1 / 6 + v) * z := by
    apply mul_le_mul_of_nonneg_right _ hz.le
    linarith only [hv, hl, mul_nonneg hl (sub_nonneg.mpr hl')]
  have h := mul_le_mul_of_nonneg_right hj hz.le
  rw [add_mul, add_mul, add_mul, add_mul, add_mul, div_mul_cancel₀ _ hz.ne', zero_mul] at h
  linarith only [h, htan, hdz, mul_le_mul_of_nonneg_right hz' hv₀, hv₀, hz]

/-- Adding sixteen percent of (G15b) to (G15a) gives (G15c). -/
theorem self_g_fifteen_c {z v ℓ q U E r : ℝ} (hz : 0 < z)
    (hl : 0 ≤ ℓ) (hv : 0 ≤ v) (he : 0 ≤ E)
    (ha :
      0.507 * v + 0.0315 * ℓ +
        (1.20 - 0.80 * z - 1.154 * Real.sqrt v - 0.98 * v + 2.41 * ℓ) * (z * q) +
        0.80 * (z * U) + 3.2 * (z * E) + 0.10 * z * r ≤
        (1.87934 + 0.00771 * z - 1.60 / (1 - 0.2407 * z)) * z - 0.0129)
    (hb :
      -0.467 * v + 0.202 * ℓ + 0.50 * (z * q) + 2 * (z * U) + 3.7 * (z * E) +
        0.70 * z * r ≤ (2.67335 + 0.0141 * z - 2.72 / (1 - 0.2407 * z)) * z + 0.096084) :
    0.43 * v + 0.063 * ℓ +
      (1.28 - 0.80 * z - 1.154 * Real.sqrt v - 0.98 * v + 2.41 * ℓ) * (z * q) +
      3.79 * (z * E) + 1.12 * (z * U) + 0.212 * z * r ≤
      0.00248 + z * (2.3071 + 0.00997 * z - 2.0352 / (1 - 0.2407 * z)) := by
  simp only [div_eq_mul_inv] at ha hb ⊢
  linarith only [ha, hb, hz, hv, hl, sq_nonneg z, mul_nonneg hz.le he]

end HarmonicMap
