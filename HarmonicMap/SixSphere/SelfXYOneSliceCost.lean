module

public import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.Linarith

/-!
# Angular slice estimates before radial integration

III.4C.1, `main.tex` lines 14643–14675. Apply weighted Cauchy on
each slice so that the upper bounds are linear in the masses.
Completing the squares against a common scalar T keeps the weights
rational even when a mass vanishes.
-/

public section

namespace HarmonicMap

/-- The squared norm estimate for all four contributions to the functional in (XY1). -/
theorem self_xy_one_slice_cost {j A B C D X N E G : ℝ}
    (hn : 0 ≤ N) (he : 0 ≤ E) (hg : 0 ≤ G)
    (ha : A ^ 2 ≤ (X + 6.8 ^ 2 * N / 6) * j ^ 2)
    (hb : B ^ 2 ≤ 1.1 ^ 2 * N * j ^ 2)
    (hc : C ^ 2 ≤ 3.3 ^ 2 * 1.5 * E * j ^ 2) (hd : D ^ 2 ≤ 3.3 ^ 2 * G * j ^ 2) :
    (A + B + C + D) ^ 2 ≤ (3.13 * X + 50.2 * N + 54.45 * (E + 0.6 * G)) * j ^ 2 := by
  have hw (T : ℝ) : 2 * (A + B + C + D) * T ≤
      3.13 * A ^ 2 + 21.5 * B ^ 2 + 3.333 * C ^ 2 + 2.999 * D ^ 2 + T ^ 2 := by
    linarith only [sq_nonneg (3.13 * A - T), sq_nonneg (21.5 * B - T),
      sq_nonneg (3.333 * C - T), sq_nonneg (2.999 * D - T), sq_nonneg T]
  linarith only [hw (A + B + C + D), ha, hb, hc, hd, mul_nonneg hn (sq_nonneg j),
    mul_nonneg he (sq_nonneg j), mul_nonneg hg (sq_nonneg j)]

/-- The squared norm estimate for the angular average of the functional in (XY1). -/
theorem self_xy_one_slice_avg {j A B C N E G : ℝ}
    (hn : 0 ≤ N) (he : 0 ≤ E) (hg : 0 ≤ G)
    (ha : A ^ 2 ≤ 6.6 ^ 2 * N / 36 * j ^ 2)
    (hb : B ^ 2 ≤ 5 * 19.8 ^ 2 / 12 / 36 * E * j ^ 2)
    (hc : C ^ 2 ≤ 3.3 ^ 2 / 6 * G * j ^ 2) :
    (A + B + C) ^ 2 ≤ (9 * N + 8.76 * (E + 0.6 * G)) * j ^ 2 := by
  have hw (T : ℝ) : 2 * (A + B + C) * T ≤
      7.4 * A ^ 2 + 1.93 * B ^ 2 + 2.895 * C ^ 2 + T ^ 2 := by
    linarith only [sq_nonneg (7.4 * A - T), sq_nonneg (1.93 * B - T),
      sq_nonneg (2.895 * C - T), sq_nonneg T]
  linarith only [hw (A + B + C), ha, hb, hc, mul_nonneg hn (sq_nonneg j),
    mul_nonneg he (sq_nonneg j), mul_nonneg hg (sq_nonneg j)]

end HarmonicMap
