module

public import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# Norm and angular average of the weak interaction

III.4C.1, `main.tex` lines 14643–14675. In each estimate, combine
the last two terms by weighted Cauchy before applying (4C.1). The
two squares use the ratios 9/10 and 3/2 dictated by the 0.6 weight.
-/

public section

namespace HarmonicMap

/-- The four norm contributions to the functional in (XY1). -/
theorem self_xy_one_norm {j A B C D E G : ℝ} (hj : 0 ≤ j) (he : 0 ≤ E) (hg : 0 ≤ G)
    (h : E + 0.6 * G ≤ 0.48) (ha : A ^ 2 ≤ (1.91 ^ 2 + 6.8 ^ 2 * 0.074 / 6) * j ^ 2)
    (hb : B ^ 2 ≤ 1.1 ^ 2 * 0.074 * j ^ 2) (hc : C ^ 2 ≤ 3.3 ^ 2 * 1.5 * E * j ^ 2)
    (hd : D ^ 2 ≤ 3.3 ^ 2 * G * j ^ 2) :
    A + B + C + D ≤ 6.43 * j := by
  have hA : A ≤ 2.06 * j := by
    apply le_of_sq_le_sq _ (by positivity)
    linarith only [ha, sq_nonneg j]
  have hB : B ≤ 0.30 * j := by
    apply le_of_sq_le_sq _ (by positivity)
    linarith only [hb, sq_nonneg j]
  have hCD : C + D ≤ 4.07 * j := by
    apply le_of_sq_le_sq _ (by positivity)
    have hs : (C + D) ^ 2 ≤ 34.5 * (E + 0.6 * G) * j ^ 2 := by
      linarith only [hc, hd, sq_nonneg (10 * C - 9 * D),
        mul_nonneg he (sq_nonneg j), mul_nonneg hg (sq_nonneg j)]
    linarith only [hs, mul_le_mul_of_nonneg_right h (sq_nonneg j), sq_nonneg j]
  linarith only [hA, hB, hCD]

/-- Only the two low degrees and the trace term contribute to the angular average. -/
theorem self_xy_one_average {j A B C E G : ℝ} (hj : 0 ≤ j) (he : 0 ≤ E) (hg : 0 ≤ G)
    (h : E + 0.6 * G ≤ 0.48) (ha : A ^ 2 ≤ 6.6 ^ 2 * 0.074 / 36 * j ^ 2)
    (hb : B ^ 2 ≤ 5 * 19.8 ^ 2 / 12 / 36 * E * j ^ 2)
    (hc : C ^ 2 ≤ 3.3 ^ 2 / 6 * G * j ^ 2) :
    A + B + C ≤ 2.21 * j := by
  have hA : A ≤ 0.30 * j := by
    apply le_of_sq_le_sq _ (by positivity)
    linarith only [ha, sq_nonneg j]
  have hBC : B + C ≤ 1.91 * j := by
    apply le_of_sq_le_sq _ (by positivity)
    have hs : (B + C) ^ 2 ≤ 7.59 * (E + 0.6 * G) * j ^ 2 := by
      linarith only [hb, hc, sq_nonneg (2 * B - 3 * C),
        mul_nonneg he (sq_nonneg j), mul_nonneg hg (sq_nonneg j)]
    linarith only [hs, mul_le_mul_of_nonneg_right h (sq_nonneg j), sq_nonneg j]
  linarith only [hA, hBC]

end HarmonicMap
