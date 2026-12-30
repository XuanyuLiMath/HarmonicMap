module

public import HarmonicMap.Defs.SelfXY
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-!
# Adjacent inputs to a coordinate product

III.4C.1 of `main.tex`. The cost for each pair is a direct
weighted square. Only outputs one and three require unequal weights.
-/

public section

namespace HarmonicMap

/-- Weighted square on the raising and lowering contributions to output n + 1. -/
theorem self_xy_two_pair (n : ℕ) (x y P Q : ℝ)
    (hx : x ^ 2 ≤ selfChainWeight n 0 ^ 2 * P)
    (hy : y ^ 2 ≤ selfChainWeight (n + 1) 0 ^ 2 * Q) :
    (x + y) ^ 2 ≤ selfXYUp n * P + selfXYDown (n + 2) * Q := by
  by_cases h₀ : n = 0
  · subst n
    change (x + y) ^ 2 ≤ 1.8 * selfChainWeight 0 0 ^ 2 * P +
      2.25 * selfChainWeight 1 0 ^ 2 * Q
    linarith only [sq_nonneg (4 * x - 5 * y), hx, hy]
  by_cases h₂ : n = 2
  · subst n
    change (x + y) ^ 2 ≤ 1.6 * selfChainWeight 2 0 ^ 2 * P +
      (8 / 3) * selfChainWeight 3 0 ^ 2 * Q
    linarith only [sq_nonneg (3 * x - 5 * y), hx, hy]
  simp only [selfXYUp, selfXYDown, h₀, h₂, show n + 2 ≠ 0 by omega, show n + 2 ≠ 1 by omega,
    show n + 2 ≠ 2 by omega, show n + 2 ≠ 4 by omega, ite_false, show n + 2 - 1 = n + 1 by omega]
  linarith only [sq_nonneg (x - y), hx, hy]

end HarmonicMap
