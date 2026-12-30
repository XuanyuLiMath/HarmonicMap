module

public import HarmonicMap.Defs.SelfWRSix
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Low quadratic bounds for the odd weak average

III.4B.6, `main.tex` lines 14496–14548. Keep both forms of the
weak coefficient. The sharper version is paired with the exact
weak square in (4A.3).
-/

public section

namespace HarmonicMap

/-- The two scalar coefficients for the linear terms in (4B.2). -/
theorem self_wr_four_losses (b v : ℝ) :
    0.06 * (|b| + |v|) ^ 2 ≤ 0.10 * b ^ 2 + 0.50 * v ^ 2 ∧
    0.2 * (0.689 * |b| + 2.293 * |v|) ^ 2 ≤ 0.136 * b ^ 2 + 4 * v ^ 2 := by
  constructor
  · linarith only [sq_abs b, sq_abs v, sq_nonneg (|b| - 2 * |v|), sq_nonneg b, sq_nonneg v]
  · linarith only [sq_abs b, sq_abs v, sq_nonneg (|b| - 8 * |v|), sq_nonneg b, sq_nonneg v]

/-- The low terms cover both the standalone cost in (WR4) and the cost
needed in (4B.4) after retaining the weak difference of (GP2). -/
theorem self_wr_four_low (b v : ℝ) :
    let μ := v - 0.2 * b
    let R := selfWRSixR b (10 * v)
    let Q := 18 * (μ + b / 2) ^ 2 - 7.5 * μ ^ 2 - 3.90 * b ^ 2
    let J := 0.84 * b ^ 2 + 26.3 * b * v - 74 * v ^ 2 -
      (0.10 * b ^ 2 + 0.50 * v ^ 2) - (0.136 * b ^ 2 + 4 * v ^ 2) -
      (21 * b ^ 2 - 62 * b * v + 57 * v ^ 2) / 11 -
      (4.2 * b ^ 2 + 11 * b * v + 60 * v ^ 2) / 2.6
    (-0.31) * R - 88 * v ^ 2 ≤ J ∧ -0.31 * R - (70 * v ^ 2 - Q) ≤ J := by
  intro μ R Q J
  dsimp only [R, J, Q, μ, selfWRSixR]
  constructor
  · ring_nf
    linarith only [sq_nonneg (b + 9.4 * v), sq_nonneg b, sq_nonneg v]
  · ring_nf
    linarith only [sq_nonneg (b - 1.2 * v), sq_nonneg b, sq_nonneg v]

end HarmonicMap
