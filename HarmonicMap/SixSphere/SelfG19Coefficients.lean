module

public import HarmonicMap.SixSphere.SelfG19Tangent
public import Mathlib.Analysis.Real.Sqrt
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# Spread and last-axis coefficients for (G19)

III.1.27, `main.tex` lines 10336–10399. Retain the quadratic
remainder in the spread tangent and use the lower bound on the
six-axis pair ratio after combining its two coefficients.
-/

public section

namespace HarmonicMap

/-- The two coefficients of the spread and last axis in the scalar calculation. -/
theorem self_g_nineteen_coefficients {z d v ℓ R : ℝ}
    (hz : 0 ≤ z) (hz' : z ≤ 0.388) (hd : 0 ≤ d) (hd' : d ≤ 0.226)
    (hv : v = d - (1 - ℓ) ^ 2 / 6) (hv₀ : 0 ≤ v) (hv' : v ≤ 0.059)
    (hl : 0 ≤ ℓ) (hl' : ℓ ≤ 0.10) (hR : 1 - 2.51 * v ≤ R) :
    0.0129 + (0.5664 - 0.09490 * z + 0.40 * (0.1482 - 2.51 * v) + 0.18 * v) * v +
      (0.0772 - 0.13632 / 3 - 0.12 * v) * ℓ ≤
      (0.308 * (21 * d / (9 + 23 * d)) - 0.0066) * d +
        (0.4226 + 0.0075 + 0.43 * (R - 0.8518)) * v + 0.0772 * ℓ -
        0.0374 * z * (d - 1 / 6) - 0.0675 * R * v * z := by
  have hlo : v - ℓ / 3 ≤ d - 1 / 6 := by linarith only [hv, sq_nonneg ℓ]
  have hhi : d - 1 / 6 ≤ v := by
    linarith only [hv, hl, mul_nonneg hl (sub_nonneg.mpr hl')]
  have hsq : v ^ 2 - 2 / 3 * v * ℓ ≤ (d - 1 / 6) ^ 2 := by
    linarith only [mul_le_mul_of_nonneg_left hlo hv₀, sq_nonneg (d - 1 / 6 - v)]
  have htan : 0.0129 + 0.13630 * v - 0.13632 / 3 * ℓ +
      0.18 * (v ^ 2 - 2 / 3 * v * ℓ) ≤
      (0.308 * (21 * d / (9 + 23 * d)) - 0.0066) * d := by
    linarith only [self_g_nineteen_tangent hd hd', hlo, hv₀, hl, hsq]
  have hgain : 0.40 * (0.1482 - 2.51 * v) ≤ (0.43 - 0.0675 * z) * (R - 0.8518) :=
    mul_le_mul (by linarith only [hz']) (by linarith only [hR])
      (by linarith only [hv']) (by linarith only [hz'])
  linarith only [htan, mul_le_mul_of_nonneg_right hgain hv₀,
    mul_le_mul_of_nonneg_left hhi hz, mul_nonneg hz hv₀]

/-- Young's inequality for the mixed mean term of (G19). -/
theorem self_g_nineteen_young {B Q W : ℝ} (hB : 0 ≤ B) (hQ : 0 ≤ Q) (hW : 0 ≤ W) :
    2.35 * Real.sqrt (B * (Q + W)) ≤ 4.05 * B + 0.341 * (Q + W) := by
  have h := mul_nonneg hB (add_nonneg hQ hW)
  apply le_of_sq_le_sq _ (by positivity)
  linarith only [h, Real.sq_sqrt h, sq_nonneg (4.05 * B - 0.341 * (Q + W))]

end HarmonicMap
