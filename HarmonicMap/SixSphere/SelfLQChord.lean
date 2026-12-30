module

public import HarmonicMap.Defs.SelfLQ
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum

/-!
# Interpolating the determinant tests in (FI2)

III.7B.1 of `main.tex`. Subtract the squared numerator from
the proposed upper bound times a lower bound on the
denominator. The result is concave in g.
-/

open MeasureTheory Metric Set
open scoped RealInnerProductSpace

public section

namespace HarmonicMap

private theorem lq_identity (a b d e u v g : ℝ) :
    let F := fun t => (a + b * t) * (d + e * t) - (u + v * t) ^ 2
    8.6 * F g = (8.6 - g) * F 0 + g * F 8.6 +
      8.6 * (v ^ 2 - b * e) * g * (8.6 - g) := by
  intro F
  unfold F
  ring

/-- It suffices to test the two endpoint determinants and the quadratic coefficient. -/
theorem self_lq_chord {a b d e u v g z : ℝ}
    (hg : 0 ≤ g) (hg' : g ≤ 8.6) (hp : 0 ≤ a + b * g) (hz : 0 < z)
    (h : d + e * g ≤ z) (hc : b * e ≤ v ^ 2) (h₀ : u ^ 2 ≤ a * d)
    (h₁ : (u + v * 8.6) ^ 2 ≤ (a + b * 8.6) * (d + e * 8.6)) :
    (u + v * g) ^ 2 / z ≤ a + b * g := by
  have ht := sub_nonneg.mpr hg'
  have hq := mul_nonneg (mul_nonneg (mul_nonneg (show (0 : ℝ) ≤ 8.6 by norm_num)
    (sub_nonneg.mpr hc)) hg) ht
  have h₂ := mul_nonneg ht (sub_nonneg.mpr h₀)
  have h₃ := mul_nonneg hg (sub_nonneg.mpr h₁)
  refine (div_le_iff₀ hz).mpr (le_trans ?_ (mul_le_mul_of_nonneg_left h hp))
  linarith only [lq_identity a b d e u v g, hq, h₂, h₃]

end HarmonicMap
