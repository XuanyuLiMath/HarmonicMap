module

public import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith

/-!
# III.1.8. Endpoint estimate for the mean coefficient

After clearing the three positive denominators, the coefficients of
degrees two through four are negative. Bound these powers successively
using the right endpoint of the interval in (21).
-/

public section

namespace HarmonicMap

/-- The rational inequality for (MM) at zero mean. -/
theorem self_mean_endpoint {z : ℝ} (hz : 0 ≤ z) (hz' : z ≤ 2.323) :
    0.74 + 1.45 * z ≤ -3.81 + (10.666 - 1.6 / (1 - 0.241 * z)) /
      (1 - 37 * z / 216) - 4.5 / (1 + z / 8) := by
  have h₁ : 0 < 1 - z * 0.241 := by linarith only [hz']
  have h₂ : 0 < 216 - z * 37 := by linarith only [hz']
  have h₃ : 0 < 8 + z := by linarith only [hz]
  have hsq := mul_le_mul_of_nonneg_right hz' hz
  have hcu := mul_le_mul_of_nonneg_right hz' (sq_nonneg z)
  have hqu := mul_le_mul_of_nonneg_right hz' (pow_nonneg hz 3)
  field_simp [h₁, h₂, h₃]
  linarith only [hz, hsq, hcu, hqu]

end HarmonicMap
