module

public import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-!
# The final quadratic bound in (FR6)

III.7C.4 of `main.tex`. Below the breakpoint the linear coefficient of
`p` is negative, so it suffices to check the two endpoints for `p²`.
Above the breakpoint all three coefficients of the quadratic in `g`
are positive.
-/

public section

namespace HarmonicMap

/-- Nonnegativity of the combined lower bounds for the coefficients in (FR6). -/
theorem self_mn_finish {p g : ℝ} (hp : 0 ≤ p) (hp' : p ≤ 1)
    (hg : 0 ≤ g) (hg' : g ≤ 5 / 3) :
    let y := p ^ 2
    0 ≤ 4.352 - 4.282 * p - 0.587 * y + 5.27 * max (p - 0.852) 0 +
      (-3.714 + 3.523 * p + 1.10 * y) * g + (1.122 - 0.725 * p - 0.345 * y) * g ^ 2 := by
  intro y
  rcases le_total p 0.852 with h | h
  · rw [max_eq_right (sub_nonpos.mpr h)]
    have hl : -4.282 + 3.523 * g - 0.725 * g ^ 2 ≤ 0 := by
      linarith only [hg', sq_nonneg (g - 5 / 3)]
    have hlin := mul_le_mul_of_nonpos_right h hl
    rcases le_total 0 (-0.587 + 1.10 * g - 0.345 * g ^ 2) with hc | hc
    · have hy : 0 ≤ y := sq_nonneg p
      linarith only [hlin, mul_nonneg hy hc, sq_nonneg (g - 0.71), sq_nonneg g, hg]
    · have hy : y ≤ 0.726 := by
        have hsq := pow_le_pow_left₀ hp h 2
        unfold y
        linarith only [hsq]
      linarith only [hlin, mul_le_mul_of_nonpos_right hy hc, sq_nonneg g, hg]
  · rw [max_eq_left (sub_nonneg.mpr h)]
    have hy : y ≤ 1 := pow_le_one₀ hp hp'
    have hy' : 0.852 ^ 2 ≤ y := pow_le_pow_left₀ (by norm_num) h _
    have hb : 0 ≤ -3.714 + 3.523 * p + 1.10 * y := by linarith only [h, hy']
    have hc : 0 ≤ 1.122 - 0.725 * p - 0.345 * y := by linarith only [hp', hy]
    linarith only [h, hy, mul_nonneg hb hg, mul_nonneg hc (sq_nonneg g)]

end HarmonicMap
