module

public import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# The scalar contradiction for (G14)

III.1.22, `main.tex` lines 9506–9529. Clearing the spread denominator
gives a concave quadratic, so the negative numerator is bounded from
below by its endpoint estimate. This suffices when `z ≥ .388`.
-/

public section

namespace HarmonicMap

/-- The reduced inequality (J9) forces the improved upper bound on `z`. -/
theorem self_g_fourteen_scalar {z d R : ℝ} (hz : 0 < z) (hz' : z ≤ 0.44)
    (hd : 0.135 ≤ d) (hd' : d ≤ 0.226) (hr : 0.72 * (d - 1 / 6) ≤ d * R)
    (hj : 2.72 / (1 - 0.2407 * z) - 2.6652 - 0.0141 * z - 0.0489 * d +
      (-0.6605 + 0.308 * (21 * d / (9 + 23 * d)) + 0.098 * R) * d / z ≤ 0) :
    z < 0.388 := by
  by_contra! h
  have hp : 0 < 1 - 0.2407 * z := by linarith only [hz']
  have hc : 3 ≤ 2.72 / (1 - 0.2407 * z) := by
    rw [le_div_iff₀ hp]
    linarith only [h]
  have hlo : -0.122 ≤ (-0.6605 + 0.308 * (21 * d / (9 + 23 * d))) * d +
      0.098 * (0.72 * (d - 1 / 6)) := by
    have hden : 0 < 9 + 23 * d := by linarith only [hd]
    field_simp
    linarith only [hd, hd', mul_nonneg (sub_nonneg.mpr hd) (sub_nonneg.mpr hd')]
  have hq : -0.315 ≤ (-0.6605 + 0.308 * (21 * d / (9 + 23 * d)) + 0.098 * R) * d / z := by
    rw [le_div_iff₀ hz]
    linarith only [h, hlo, hr]
  linarith only [hj, hc, hq, hz', hd']

end HarmonicMap
