module

public import Mathlib.Basic.Real.Basic
import HarmonicMap.SixSphere.SelfG10Exclusion
import Mathlib.Tactic.Linarith

/-!
# The scalar contradiction in (G12)

III.1.20, `main.tex` lines 8908–8924 and 9235–9264. The tangent from
(G10) controls the numerator in (J7). In the upper bound use the endpoint
.088 for .014 of the coefficient of the spread, leaving .09 times the
excess over .059. The remaining reciprocal term admits a single square bound.
-/

public section

namespace HarmonicMap

/-- **III.1.20, (G12).** The comparison (J7) rules out the remaining
interval of centered spreads between .059 and .088. -/
theorem self_g_twelve_scalar {z d v ℓ : ℝ} (hz : 0 < z) (hz' : z ≤ 0.44)
    (hd : 0 ≤ d) (hd' : d ≤ 0.25) (hl : 0 ≤ ℓ) (hl' : ℓ ≤ 0.16)
    (hv : v = d - (1 - ℓ) ^ 2 / 6) (hv' : v ≤ 0.088)
    (hj : 1.60 / (1 - 0.2407 * z) - 1.8689 - 0.00771 * z - 0.0374 * d - 0.104 * v +
      ((0.308 * (21 * d / (9 + 23 * d)) - 0.0066) * d + 0.486 * v + 0.0538 * ℓ) / z ≤ 0) :
    v < 0.059 := by
  refine lt_of_not_ge fun hv₀ => ?_
  have hf : 0.0216 + 0.15 * (v - 0.059) - 0.054 * ℓ ≤
      (0.308 * (21 * d / (9 + 23 * d)) - 0.0066) * d := by
    linarith only [self_g_ten_tangent hd, hv, hv₀, hl, sq_nonneg ℓ]
  have hlow : 0.0216 + 0.486 * 0.059 - 0.0002 * 0.16 + 0.636 * (v - 0.059) ≤
      (0.308 * (21 * d / (9 + 23 * d)) - 0.0066) * d + 0.486 * v + 0.0538 * ℓ := by
    linarith only [hf, hl']
  have hc : 1.8689 + 0.00771 * z + 0.0374 * d + 0.104 * v ≤
      1.8882 + 0.09 * (v - 0.059) := by
    linarith only [hz', hd', hv']
  have hp : 0 < 1 - 0.2407 * z := by linarith only [hz']
  have hbase : z * (1.8882 - 1.60 / (1 - 0.2407 * z)) < 0.0496 := by
    rw [mul_sub, ← mul_div_assoc, sub_lt_comm, lt_div_iff₀ hp]
    linarith only [sq_nonneg (2 * 1.8882 * 0.2407 * z - (1.8882 - 1.60 + 0.2407 * 0.0496))]
  have hupp : z * (1.8689 + 0.00771 * z + 0.0374 * d + 0.104 * v -
      1.60 / (1 - 0.2407 * z)) < 0.0496 + 0.04 * (v - 0.059) := by
    linarith only [hbase, mul_le_mul_of_nonneg_left hc hz.le,
      mul_le_mul_of_nonneg_right hz' (sub_nonneg.mpr hv₀), hv₀]
  have h := mul_le_mul_of_nonneg_right hj hz.le
  rw [add_mul, div_mul_cancel₀ _ hz.ne', zero_mul] at h
  linarith only [h, hlow, hupp, hv₀]

end HarmonicMap
