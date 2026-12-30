module

public import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.Linarith

/-!
# Uniform cost of the three strong modes

III.3E.7, `main.tex` lines 13564–13580. For (M.12), complete the squares
in Q and N first, retaining 8 as the last pivot for W.
-/

public section

namespace HarmonicMap

/-- The loss in the strong block of (M.10) is bounded by R(m) in (M.12). -/
theorem self_moment_twelve_cost {m Q W N : ℝ} (hm : 0 ≤ m) (hm' : m ≤ 0.232)
    (hQ : 0 ≤ Q) (hN : 0 ≤ N) :
    -(0.008 + 0.112 * m + m ^ 2) ≤ (23.4 - 51.1 * m) * Q ^ 2 + 10 * W ^ 2 +
      (16.1 + 6 * m) * N ^ 2 - 6.62 * Q * W - 8.21 * W * N -
      (0.069 + 5.47 * m) * Q - 0.367 * W - (0.268 + 3.2 * m) * N := by
  let f := 0.069 + 5.47 * m
  let j := 0.268 + 3.2 * m
  -- Clear the denominators from the first two pivots, 23.08 and 32.2.
  let d : ℝ := 2308 * 3220
  let w := d * 0.367 + 662 * 3220 * f + 821 * 2308 * j
  have hw : d * -(0.008 + 0.112 * m + m ^ 2) ≤
      8 * d * W ^ 2 - w * W - 161000 * f ^ 2 - 115400 * j ^ 2 := by
    have h := sq_nonneg (16 * d * W - w)
    dsimp only [w, d, f, j] at h ⊢
    linarith only [h, sq_nonneg m, hm]
  have hq : 11.54 * Q ^ 2 ≤ (23.4 - 51.1 * m) * Q ^ 2 :=
    mul_le_mul_of_nonneg_right (by linarith only [hm']) (pow_nonneg hQ 2)
  have hn : 16.1 * N ^ 2 ≤ (16.1 + 6 * m) * N ^ 2 :=
    mul_le_mul_of_nonneg_right (by linarith only [hm]) (pow_nonneg hN 2)
  dsimp only [w, d] at hw
  change _ ≤ _ + _ - _ - _ - f * Q - _ - j * N
  linarith only [hw, hq, hn, sq_nonneg W, sq_nonneg (23.08 * Q - 6.62 * W - f),
    sq_nonneg (32.2 * N - 8.21 * W - j)]

end HarmonicMap
