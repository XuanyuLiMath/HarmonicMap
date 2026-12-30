module

public import Mathlib.Analysis.Real.Sqrt
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# The uniform skew coefficient

III.7C.2 of `main.tex`. Bound the rational loss in (FI5) by
an affine function of g and absorb the square root in the p² terms.
-/

public section

namespace HarmonicMap

/-- The skew coefficient admits the choice Z_N = 18.5 throughout the range. -/
theorem self_mk_skew {p g ν ζ t u N : ℝ} (hp : 0 ≤ p) (hp' : p ≤ 1) (hg : 0 ≤ g)
    (hν : ν ≤ 1 / 112) (hζ : ζ ≤ g / (188 + 60 * g))
    (ht : (1 + 0.28 * p + 0.04 * p ^ 2) * (g + (0.05 + 0.19 * p ^ 2)) ≤ t)
    (hu : u ≤ 1 + 0.60 * g + 0.494 * p ^ 2 * Real.sqrt g) (hn : N ≤ 0.018) :
    18.5 ≤ 25.7 - u - 645 * ν - (17800 / 7) * ζ - (460 / 7) * g * N + 11.68 * t := by
  have hz : (17800 / 7) * ζ ≤ 1 + 9.89 * g := by
    refine (mul_le_mul_of_nonneg_left hζ (by positivity : (0 : ℝ) ≤ 17800 / 7)).trans ?_
    rw [← mul_div_assoc, div_le_iff₀ (by positivity)]
    linarith only [sq_nonneg (g - 0.53), hg]
  have hs : Real.sqrt g ≤ (1 + g) / 2 := by
    linarith only [sq_nonneg (Real.sqrt g - 1), Real.sq_sqrt hg]
  have ht' : (1 + 0.28 * p ^ 2) * (g + (0.05 + 0.19 * p ^ 2)) ≤ t := by
    refine le_trans (mul_le_mul_of_nonneg_right ?_ (by positivity)) ht
    linarith only [mul_le_mul_of_nonneg_left hp' hp, sq_nonneg p]
  linarith only [ht', hu, hν, hz, hg, mul_le_mul_of_nonneg_left hn hg,
    mul_le_mul_of_nonneg_left hs (sq_nonneg p), sq_nonneg p, sq_nonneg (p ^ 2),
    mul_nonneg (sq_nonneg p) hg]

end HarmonicMap
