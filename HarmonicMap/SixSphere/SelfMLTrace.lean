module

public import Mathlib.Analysis.Real.Sqrt
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum.OfScientific

/-!
# The trace comparison (FI28)

III.7C.3 of `main.tex`. Use the tangent estimate for the square root
in the bound on u, then combine the linear and cubic terms in p.
-/

public section

namespace HarmonicMap

/-- Inserting (FI29) into the trace row of (FI7) yields (FI28). -/
theorem self_ml_trace {p g R l t u Y H : ℝ} (hp : 0 ≤ p) (hg : 0 ≤ g)
    (hR : 0 ≤ R) (hl : 0 ≤ l)
    (ht : (1 + 0.28 * p + 0.04 * p ^ 2) *
      (g + (0.05 + 0.19 * p ^ 2) + 0.08 * (R + 10 * l)) ≤ t)
    (hu : u ≤ 1.007 - 0.35 * p ^ 2 + 0.085 * (10 * l) + 0.494 * p ^ 2 * Real.sqrt g)
    (hy : Y ≤ 0.018)
    (hh : -5.65 + 1.80 * R + 0.098 * (14.4 * p ^ 2 + 9.6 * (R + 10 * l)) - 5.30 * g ≤ H) :
    13.24 - 3.78 * p ^ 2 + (5.57 + 3.27 * p) * g - (10.33 - 0.26 * p) * R -
      (4.72 - 1.26 * p) * (10 * l) ≤
    19.3158 - 8.216 * p ^ 2 - 28.08 * l - 14 * R - u - (37 - 10 * p) * l -
      44.5 * g * Y + H + 11.68 * t := by
  have hroot : 0.494 * Real.sqrt g ≤ 0.1976 + 0.30875 * g := by
    linarith only [sq_nonneg (Real.sqrt g - 0.8), Real.sq_sqrt hg]
  have hu' : u ≤ 1.007 + 0.085 * (10 * l) - 0.1524 * p ^ 2 + 0.30875 * p ^ 2 * g := by
    linarith only [hu, mul_le_mul_of_nonneg_left hroot (sq_nonneg p)]
  have hp' : 0.637 * p ^ 2 ≤ 0.16352 * p + 0.621376 * p ^ 3 := by
    linarith only [mul_nonneg hp (sq_nonneg (0.637 * p - 2 * 0.16352)), pow_nonneg hp 3]
  linarith only [ht, hu', hh, mul_le_mul_of_nonneg_left hy hg, hp', sq_nonneg p,
    pow_nonneg hp 4, hg, hR, hl, mul_nonneg hp hg, mul_nonneg hp hR, mul_nonneg hp hl,
    mul_nonneg (sq_nonneg p) hg, mul_nonneg (sq_nonneg p) hR, mul_nonneg (sq_nonneg p) hl]

end HarmonicMap
