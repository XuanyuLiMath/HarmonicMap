module

public import HarmonicMap.SixSphere.SelfWGWeights
public import Mathlib.Analysis.Real.Sqrt
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# The two remaining adjacent pairings

III.4G.1 of `main.tex`, lines 15958–15985. The weight comparison
allows the mean term to use the larger denominator. For the remainder
the coefficient vanishes whenever the strong energy is zero.
-/

public section

namespace HarmonicMap

private theorem wg_mean_square {N d k : ℝ} (hd : 0 < d) (hn : N ^ 2 ≤ 24 * d * k)
    (e X : ℝ) : N / Real.sqrt 6 * e * X ≤ d * e ^ 2 + k * X ^ 2 := by
  have h : (N / Real.sqrt 6) ^ 2 ≤ 4 * d * k := by
    rw [div_pow, Real.sq_sqrt (by norm_num)]
    linarith only [hn]
  apply le_of_mul_le_mul_left _ hd
  linarith only [sq_nonneg (2 * d * e - N / Real.sqrt 6 * X),
    mul_le_mul_of_nonneg_right h (sq_nonneg X)]

/-- Completing the mean square with the change of denominator in III.4G.1. -/
theorem self_wg_mean (P s N e X : ℝ) (hp : 0 ≤ P) (hs : 0 ≤ s)
    (h : s ≤ 5.13 * P) (hn : N ^ 2 ≤ 7090 * s) :
    let W := 15.375 - 10 / (1 + 5.5 * P)
    N / Real.sqrt 6 * e * X ≤ (W + 6 * s) * e ^ 2 +
      (N ^ 2 / (24 * (W + 10 * s)) + 5.23 * s) * X ^ 2 := by
  intro W
  obtain ⟨hw, hb⟩ : 5.375 ≤ W ∧ 4 * 7090 * s ≤ 24 * 5.23 * ((W + 10 * s) * (W + 6 * s)) :=
    self_wg_weights P s hp hs h
  have hW : 0 < W := by linarith only [hw]
  have ht : 0 < 24 * (W + 10 * s) := by positivity
  refine wg_mean_square (by positivity) ?_ e X
  apply le_of_mul_le_mul_left _ ht
  rw [mul_left_comm (24 * (W + 10 * s)) (24 * (W + 6 * s)),
    mul_add (24 * (W + 10 * s)), mul_div_cancel₀ _ ht.ne']
  linarith only [mul_le_mul_of_nonneg_right hn hs, mul_le_mul_of_nonneg_right hb hs]

/-- The remainder bound also holds at zero energy, where the source vanishes. -/
theorem self_wg_remainder (s N e X : ℝ) (hs : 0 ≤ s) (hn : N ^ 2 ≤ 7090 * s) :
    N / Real.sqrt 6 * e * X ≤ 36 * s * e ^ 2 + N ^ 2 / (864 * s) * X ^ 2 := by
  rcases hs.eq_or_lt with hz | hpos
  · subst s
    have hN : N = 0 := sq_eq_zero_iff.mp (le_antisymm (by simpa using hn) (sq_nonneg _))
    simp [hN]
  refine wg_mean_square (by positivity) (le_of_eq ?_) e X
  rw [show 24 * (36 * s) = 864 * s by ring, mul_div_cancel₀ _ (by positivity)]

end HarmonicMap
