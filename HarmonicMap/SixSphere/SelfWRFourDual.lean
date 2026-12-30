module

public import HarmonicMap.Defs.SelfWRSix
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Dual norm estimates for the odd-average coefficients

III.4B.5, `main.tex` lines 14388–14406. In the coordinates b and μ the
weak budget is diagonal. Apply the same weighted Cauchy inequality to
both linear forms and bound the higher powers of x by its square.
-/

public section

namespace HarmonicMap

/-- Dual norm bound for a linear functional of the two weak moments in III.4B–4C. -/
theorem self_wr_dual (b μ u v : ℝ) {L : ℝ}
    (h : 0.03857 * (u ^ 2 / 0.15 + v ^ 2 / 6.5) ≤ L) :
    (u * b + v * μ) ^ 2 ≤ L * ((0.15 * b ^ 2 + 6.5 * μ ^ 2) / 0.03857) := by
  refine le_trans ?_ (mul_le_mul_of_nonneg_right h (by positivity))
  ring_nf
  linarith only [sq_nonneg (6.5 * u * μ - 0.15 * v * b)]

/-- Pointwise bounds for C and A relative to R in the simultaneous estimate (W4b). -/
theorem self_wr_four_dual (b Y x : ℝ) (hx : 0 ≤ x) (hx' : x ≤ 1) :
    let v := Y / 10
    let μ := v - 0.2 * b
    let h := 0.69 * b - 3.5 * v
    let K := 0.45 * b + 1.5 * v
    let B := 62.5 * (h + (x - 1 / 7) * K) + 20 * (1 - x) * K
    let C := B + (b + 95 * μ)
    let A := selfWRSixA b Y x
    let R := selfWRSixR b Y
    let P := 88 + 62 * x + 286 * x ^ 2
    let T := 65 + 23 * x + 87 * x ^ 2
    C ^ 2 ≤ P * R ∧ A ^ 2 ≤ T * R := by
  intro v μ h K B C A R P T
  have hC : C = (243 / 28 + 255 / 8 * x) * b + (-750 / 7 + 255 / 4 * x) * μ := by
    dsimp only [C, B, h, K, μ]
    ring
  have hA : A = (193 / 35 + 499 / 28 * x + 3 / 32 * x ^ 2) * b +
      (-13681 / 140 + 1387 / 56 * x + 3 / 16 * x ^ 2) * μ := by
    dsimp only [A, selfWRSixA, μ, v]
    ring
  rw [hC, hA]
  constructor
  · apply self_wr_dual
    unfold P
    ring_nf
    linarith only [hx, sq_nonneg x]
  · apply self_wr_dual
    unfold T
    ring_nf
    have hs := sub_nonneg.mpr hx'
    linarith only [hx, sq_nonneg x, mul_nonneg (sq_nonneg x) hs, mul_nonneg (pow_nonneg hx 3) hs]

end HarmonicMap
