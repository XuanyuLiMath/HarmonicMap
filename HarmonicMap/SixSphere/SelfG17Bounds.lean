module

public import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.Linarith

/-!
# Rational bounds for the first moments

III.1.25, `main.tex` lines 10002–10030. Use the fourth-order
expansion and tangents at one quarter in (RB). For (G15a) the
cleared cubic has a positive lower bound by a sum of squares.
-/

public section

namespace HarmonicMap

/-- **(RB)** The quadratic upper bound on the right side of (G15c). -/
theorem self_g_seventeen_bounds {z : ℝ} (hz : 0 ≤ z) (hz' : z ≤ 0.388) :
    0.00248 + z * (2.3071 + 0.00997 * z - 2.0352 / (1 - 0.2407 * z)) <
      0.03856 - 0.4799 * (z - 0.248021 / 0.9598) ^ 2 := by
  have hd : 0 < 1 - 0.2407 * z := by linarith only [hz']
  calc
    _ ≤ 0.00248 + 0.2719 * z - 0.4799 * z ^ 2 - 0.1179 * z ^ 3 - 0.02837 * z ^ 4 := by
      have h : (z * (2.3071 + 0.00997 * z) -
          (0.2719 * z - 0.4799 * z ^ 2 - 0.1179 * z ^ 3 - 0.02837 * z ^ 4)) *
          (1 - 0.2407 * z) ≤ z * 2.0352 := by
        linarith only [sq_nonneg z, pow_nonneg hz 3, pow_nonneg hz 4, pow_nonneg hz 5]
      rw [← le_div_iff₀ hd, mul_div_assoc] at h
      linarith only [h]
    _ ≤ 0.006497 + 0.248021 * z - 0.4799 * z ^ 2 := by
      have h := sq_nonneg (z - 0.25)
      linarith only [hz, h, mul_nonneg hz h, mul_nonneg (sq_nonneg z) h]
    _ < _ := by linarith only

/-- The uniform upper bound on the right side of (G15a). -/
theorem self_g_seventeen_a_bound {z : ℝ} (hz : 0 ≤ z) (hz' : z ≤ 0.388) :
    (1.87934 + 0.00771 * z - 1.60 / (1 - 0.2407 * z)) * z - 0.0129 < 0.03460 := by
  have hd : 0 < 1 - 0.2407 * z := by linarith only [hz']
  have h : ((1.87934 + 0.00771 * z) * z - 0.0129 - 0.03460) * (1 - 0.2407 * z) <
      z * 1.60 := by
    linarith only [mul_nonneg hz (sq_nonneg (z - 0.32)),
      sq_nonneg (z - 0.326), sq_nonneg (z - 0.327)]
  rw [← lt_div_iff₀ hd, mul_div_assoc] at h
  linarith only [h]

end HarmonicMap
