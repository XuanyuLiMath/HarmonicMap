module

public import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.Linarith

/-!
# Cancellation of the weak first-mode charges

III.4G.4 of `main.tex`. The two signed sources are bounded by their absolute
integrals. The diagonal, mean and first-mode costs then cancel in pairs.
-/

public section

namespace HarmonicMap

/-- Eliminate the (WH6) sources, the two shifts, the (WH10) cost and the remaining (4F.1)
allowance. The left side retains the (WH12) fees and the signs of all three raw interactions. -/
theorem self_wz_balance {N R L H K M I U F C B A D X G J W Y P Q T : ℝ}
    (hl : N - R + L ≤ H + K)
    (hg : M + K - I - U ≤ F + C + B)
    (hf : |A| + |D| + X + (G + F) ≤ J + W + Y + P + Q)
    (hs : T + L = I + A + D) :
    N + X + G + M ≤ J + W + Y + R + T + U + H + B + C + P + Q := by
  linarith only [hl, hg, hf, hs, neg_le_abs A, neg_le_abs D]

end HarmonicMap
