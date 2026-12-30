module

public import HarmonicMap.SixSphere.SelfOSRemainder
public import HarmonicMap.SixSphere.SelfOSTwoModes
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Completing the symmetric remainder square

III.5F.4 of `main.tex`. The three contributions to the
mixed term are handled with the same mass X. The overlap
bound uses the moment in the direction of height times radius.
-/

open MeasureTheory

public section

namespace HarmonicMap

/-- Rounding of the radial mean is valid for both signs of the coefficient. -/
theorem self_os_round {p V : ℝ} (hp : 0 ≤ p) (hp' : p ≤ 1) (hv : -0.616 ≤ V) :
    let C := 5.64 - 6.70 * p
    (-1.39) + 0.7363 * C ≤ V + C * (15 * Real.pi / 64) - 0.734 := by
  intro C
  have hc : -1.06 ≤ C := by unfold C; linarith only [hp']
  have hc' : C ≤ 5.64 := by unfold C; linarith only [hp]
  have hlo : 0.736 ≤ 15 * Real.pi / 64 := by linarith only [Real.pi_gt_d6]
  have hhi : 15 * Real.pi / 64 ≤ 0.737 := by linarith only [Real.pi_lt_d6]
  rcases le_total C 0 with h | h
  · linarith only [hv, hc, mul_le_mul_of_nonpos_left hhi h]
  · linarith only [hv, hc', mul_le_mul_of_nonneg_left hlo h]

/-- The projection payment in (5F.5) and the unweighted gap absorb the mixed term. -/
theorem self_os_split {p b X y A : ℝ} (hp : 0 ≤ p) (hp' : p ≤ 1) (hx : 0 ≤ X)
    (hy : y ^ 2 ≤ 2 / 147 * X) :
    let C := 5.64 - 6.70 * p
    let B := 4.52 - 2.23 * p ^ 2
    let m := 0.53 + 0.172 * |C| + 0.0585 * B
    let t := min 2.45 (3.52 - 2.14 * p)
    let u := 0.17 * p ^ 2 / (1 - 0.86 * p ^ 2)
    let L := -1.39 + 0.7363 * C + 0.666 * p ^ 2 + 0.1776 + 1.0212 * p ^ 2 - 3 * B / 28
    L * b ^ 2 + (12 - 2.44 - 0.734 - 1.06 - 1.13) * X -
      2 * m * |b| * Real.sqrt X ≤ A →
    0 ≤ A + 0.8 * u * (b ^ 2 + X) + t * u * (21 / 2 * (2 / 7 * b + y) ^ 2) := by
  intro C B m t u L h
  have hl : 0 ≤ L - m ^ 2 / 4.85 + (0.8 + 0.75 * t) * u := self_os_remainder hp hp'
  have hm : (0.8 + 0.75 * t) * u * b ^ 2 ≤ 1.5 * X + 0.8 * u * (b ^ 2 + X) +
      t * u * (21 / 2 * (2 / 7 * b + y) ^ 2) := self_os_two_modes hp hp' hx hy b
  have hs : 2 * m * |b| * Real.sqrt X ≤ m ^ 2 / 4.85 * b ^ 2 + 4.85 * X := by
    have hq := sq_nonneg (m * |b| - 4.85 * Real.sqrt X)
    rw [sub_sq, mul_pow, mul_pow, sq_abs, Real.sq_sqrt hx] at hq
    rw [show m ^ 2 / 4.85 = 20 / 97 * m ^ 2 by ring]
    linarith only [hq]
  linarith only [h, hs, hm, hx, mul_nonneg hl (sq_nonneg b)]

end HarmonicMap
