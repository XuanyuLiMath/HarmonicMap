module

public import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum.OfScientific

/-!
# The remaining weak average terms in (XY3a)

III.4C.4, `main.tex` lines 14835–14872. Charge the mixed term in
the mean to the two diagonal coefficients and retain the separate
odd remainder term for angular degree one.
-/

public section

namespace HarmonicMap

/-- The adjusted radius dominates the weak moment budget. -/
theorem self_xy_three_ratio {l R : ℝ} (hl : 0 ≤ l) (hl' : l ≤ 0.10) (hr : 0 ≤ R) :
    R ≤ R / (1 - 1.63 * l) := by
  have hp : 0 < 1 - 1.63 * l := by linarith only [hl']
  apply (le_div_iff₀ hp).mpr
  linarith only [mul_nonneg hr hl]

/-- The weak mean and its two remainders after subtracting (4C.6) and the mean cost of (XY1). -/
theorem self_xy_three_price (b v α l R τ S H E : ℝ) (hl : l ≤ 0.10) (ha : α ^ 2 = l)
    (hr : R ≤ τ) (hh : 0 ≤ H) (he : 0 ≤ E) :
    let Y := 0.2275 * b ^ 2 - 0.4 * b * v + v ^ 2 + H + l / 7 + E
    let J := 15.375 - 10 / (1 + 5.5 * S)
    0.005 * b ^ 2 + 31 * v ^ 2 + (7.324 - 2.17 * R) * H + 13.6 * (1 - τ) * E +
      J * E - 0.13 * l ≤
    0.405 * b ^ 2 + 39.8 * v ^ 2 + (18.57 - 2.17 * R) * H + (15 + J) * E -
      70 * l * v ^ 2 - 9.5 * H - (10 * τ + 3.6 * R) * E -
      (0.311 * b ^ 2 + 0.35 * v ^ 2 + 1.4 * H + E + 0.08 * α ^ 2) - 0.346 * Y := by
  intro Y J
  have hm : -0.1384 * b * v ≤ 0.01 * b ^ 2 + 0.5 * v ^ 2 := by
    linarith only [sq_nonneg (b + 7 * v), sq_nonneg b, sq_nonneg v]
  have hs : 7.324 * H + 13.6 * E ≤
      (18.57 - 9.5 - 1.4 - 0.346) * H + (15 - 1 - 0.346) * E :=
    add_le_add (mul_le_mul_of_nonneg_right (by norm_num) hh)
      (mul_le_mul_of_nonneg_right (by norm_num) he)
  unfold Y
  linarith only [ha, sq_nonneg α, hm, sq_nonneg b, sq_nonneg v, hs,
    mul_le_mul_of_nonneg_right hl (sq_nonneg v), mul_le_mul_of_nonneg_right hr he]

end HarmonicMap
