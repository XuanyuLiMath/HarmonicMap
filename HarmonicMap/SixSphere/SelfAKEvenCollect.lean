module

public import HarmonicMap.SixSphere.SelfAKEvenCoeff
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Grouping the terms in the even comparison

III.5A.3 of `main.tex`. Split the trace into its mean and deviation.
Only the square of the constant trace is rounded up.
-/

public section

namespace HarmonicMap

/-- Regroup the constant and mixed terms with the three diagonal potentials. -/
theorem self_ak_even_collect {r t x V Vₙ C Cₙ q p H h₀ X Y Z A W U J L : ℝ}
    (hr : 0 ≤ r) (hp : 0 ≤ p) (hp' : p ≤ 1) (hY : 0 ≤ Y) (hZ : 0 ≤ Z)
    (hy : C + 6.70 - L ≤ V - 0.0335 * (r * t) - q * r)
    (hz : Cₙ - L ≤ Vₙ - (8.24 * p + 0.684 * p ^ 2) * r)
    (hj :
    (39.42 + 0.2365 * t - 0.594 * 54 * (h₀ + H) -
      (0.784 + 0.002 * t) * (6.364 * p) - 0.684 * p ^ 2) * X -
      (0.0335 * t + q) * Y - (8.24 * p + 0.684 * p ^ 2) * Z -
      (3.075 - 0.684) * H ^ 2 - 0.684 * p ^ 2 * (h₀ + H) ^ 2 +
      2 * t * (0.0965 * A + W) + 1.784 * U -
      (54 * h₀ + 1.368 * p ^ 2) * A ≤ J) :
    let D := r * (39.6812 - 9.8865 * x)
    (C * Y + Cₙ * Z - L * (Y + Z + H ^ 2)) +
      ((L - D - 3.075 * r + 0.684 * (1 - p ^ 2) * r) * H ^ 2 + 2 * 9.8865 * h₀ * (r * x * H)) +
      (39.42 * r + V + 0.2365 * (r * t) - 0.594 * 54 * (r * (h₀ + H)) -
        (0.784 * r + 0.002 * (r * t)) * (6.364 * p) - 0.684 * p ^ 2 * r) * X -
      (D + 0.684 * r) * h₀ ^ 2 + 6.70 * Y + 2 * ((V + 0.0965 * (r * t)) * A + (r * t) * W) +
      (1.784 * (r * U) - (54 * h₀ + 1.368 * p ^ 2) * (r * A) -
        2 * (39.6812 + 0.684 * p ^ 2) * h₀ * (r * H)) ≤
      V * (X + 2 * A + Y) + Vₙ * Z - D * (h₀ + H) ^ 2 + r * J := by
  intro D
  have hc := mul_le_mul_of_nonneg_right (show p ^ 2 ≤ 1 from pow_le_one₀ hp hp')
    (mul_nonneg hr (sq_nonneg h₀))
  unfold D
  linarith only [mul_le_mul_of_nonneg_left hj hr, mul_le_mul_of_nonneg_right hy hY,
    mul_le_mul_of_nonneg_right hz hZ, hc]

end HarmonicMap
