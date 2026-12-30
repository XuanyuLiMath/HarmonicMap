module

public import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-!
# Pricing the signed cubic moment in (FI26)

III.3D.2, `main.tex` lines 13028–13058. The full coefficient of w
is positive on the allowed interval for η. At the upper endpoint
the remaining coefficient of η has magnitude at most 0.0801.
-/

public section

namespace HarmonicMap

/-- The part of (FI4) proportional to the squared linear norm, with the (FI3) cost. -/
theorem self_fi_twenty_six_price {s m p w η D : ℝ} (hs : 0 ≤ s) (hm : 0 ≤ m)
    (hw' : w ≤ 0.025) (hη : |η| ≤ 0.48) (hd : 9.589 ≤ D) (hd' : D ≤ 16.70) :
    0.1288 * s + s * m ^ 2 * (-2.836 + 18.8 * w + (0.708 + 6.72 * p ^ 2) / D +
      (0.037 + 8.4 * w - 2.788 / D) * η + 0.0002) ≤
      s * (0.1288 - (2.327 - (0.708 + 6.72 * p ^ 2) / D) * m ^ 2) := by
  have hD : 0 < D := by linarith only [hd]
  have hlo : 0.1669 ≤ 2.788 / D := by
    rw [le_div_iff₀ hD]
    linarith only [hd']
  have hhi : 2.788 / D ≤ 0.3271 := by
    rw [div_le_iff₀ hD]
    linarith only [hd]
  have hc : |0.037 + 8.4 * 0.025 - 2.788 / D| ≤ 0.0801 := by
    rw [abs_le]
    constructor <;> linarith only [hlo, hhi]
  have he : (0.037 + 8.4 * 0.025 - 2.788 / D) * η ≤ 0.0801 * 0.48 := by
    refine (le_abs_self _).trans ?_
    rw [abs_mul]
    exact mul_le_mul hc hη (abs_nonneg _) (by norm_num)
  have hpos : 0 ≤ 18.8 + 8.4 * η := by linarith only [(abs_le.mp hη).1]
  have hprice : -2.836 + 18.8 * w + (0.037 + 8.4 * w - 2.788 / D) * η + 0.0002 ≤
      -2.327 := by
    linarith only [he, mul_le_mul_of_nonneg_right hw' hpos]
  linarith only [mul_le_mul_of_nonneg_left hprice (mul_nonneg hs (pow_nonneg hm 2))]

end HarmonicMap
