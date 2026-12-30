module

public import Mathlib.Analysis.Real.Sqrt
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity

/-!
# The lower polynomial for (G8)

III.1.15, `main.tex` lines 8140–8149. The pair and variance terms
give the constant contribution. The positive entries give the
quadratic and linear terms in `τ L`.
-/

open scoped Real

public section

namespace HarmonicMap

/-- The positive contributions retained from (J4) dominate the polynomial
used in the endpoint comparison for (G8). -/
theorem self_g_eight_lower {τ L B d R v y T : ℝ} (hτ : 0 ≤ τ) (ht : τ ≤ 0.0603)
    (htv : τ ^ 2 * v = 0.0174 ^ 2) (htv' : 0.0174 / √12 ≤ τ * v)
    (hv : 1 / 12 ≤ v) (hy : 6.8 / 6 ≤ y) (hL : 0 ≤ L) (hB : L ^ 2 / 5 ≤ B)
    (hR : 6 * v / 7 * 0.62 ≤ d * R) (hT : T ≤ 0.00425) :
    0.0621 + 1.02 * (τ * L) ^ 2 + 0.0409 * (τ * L) ≤
      0.02797 + 0.055 * (d * R) + ((8.30 * τ - 11.42 * τ ^ 2 + 0.015 * 0.62) * v
        - 1.69 * T + 0.308 * τ * (B + (y - 1) * L)) := by
  have ha : 0.00502 ≤ τ * v := by
    refine le_trans ?_ htv'
    apply le_of_sq_le_sq _ (by positivity)
    rw [div_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 12)]
    norm_num
  have hb : 1.02 * (τ * L) ^ 2 ≤ 0.308 * τ * B := by
    have hp := mul_nonneg hτ (sq_nonneg L)
    linarith only [hp, mul_le_mul_of_nonneg_right ht hp, mul_le_mul_of_nonneg_left hB hτ]
  have hc := mul_nonneg hτ hL
  linarith only [htv, ha, hv, hR, hT, hb, hc, mul_le_mul_of_nonneg_right hy hc]

end HarmonicMap
