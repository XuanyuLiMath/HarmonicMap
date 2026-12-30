module

public import Mathlib.Basic.Real.Basic
public import Mathlib.Tactic.NormNum.OfScientific
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# The scalar remainder in the symmetric estimate

III.5F.4 of `main.tex`, (OS). On either side of 0.85 an affine
lower bound for the rational term leaves a positive quadratic.
-/

public section

namespace HarmonicMap

private theorem os_remainder_lines {p : ℝ} (hp : 0 ≤ p) (hp' : p ≤ 1) :
    let u := 0.17 * p ^ 2 / (1 - 0.86 * p ^ 2)
    1.86 * p - 1.02 ≤ (0.8 + 0.75 * 1.70) * u ∧
      3.6 * p - 2.47 ≤ (0.8 + 0.75 * 1.38) * u := by
  intro u
  have hd : 0 < 1 - 0.86 * p ^ 2 := by
    linarith only [pow_le_pow_left₀ hp hp' 2]
  unfold u
  constructor
  · rw [← mul_div_assoc, le_div_iff₀ hd]
    linarith only [mul_nonneg hp (sq_nonneg (p - 0.74)),
      sq_nonneg (2 * (921479 / 500000) * p - 17099631 / 6250000)]
  · rw [← mul_div_assoc, le_div_iff₀ hd]
    linarith only [mul_nonneg hp (sq_nonneg (p - 0.85)),
      sq_nonneg (2 * (69019 / 20000) * p - 291843 / 50000)]

/-- The coefficient left on the height projection after completing the remainder square. -/
theorem self_os_remainder {p : ℝ} (hp : 0 ≤ p) (hp' : p ≤ 1) :
    let C := 5.64 - 6.70 * p
    let B := 4.52 - 2.23 * p ^ 2
    let m := 0.53 + 0.172 * |C| + 0.0585 * B
    let t := min 2.45 (3.52 - 2.14 * p)
    let u := 0.17 * p ^ 2 / (1 - 0.86 * p ^ 2)
    0 ≤ -1.39 + 0.7363 * C + 0.666 * p ^ 2 + 0.1776 + 1.0212 * p ^ 2 -
      3 * B / 28 - m ^ 2 / 4.85 + (0.8 + 0.75 * t) * u := by
  intro C B m t u
  have hp₂ := pow_le_pow_left₀ hp hp' 2
  have hu : 0 ≤ u := div_nonneg (by positivity) (by linarith only [hp₂])
  have hm : 0 ≤ m := by
    unfold m B
    linarith only [hp₂, abs_nonneg C]
  have hbase : 2.456 - 4.934 * p + 1.926 * p ^ 2 ≤
      -1.39 + 0.7363 * C + 0.666 * p ^ 2 + 0.1776 + 1.0212 * p ^ 2 - 3 * B / 28 := by
    unfold C B
    linarith only [hp, sq_nonneg p]
  obtain ⟨h₁, h₂⟩ := os_remainder_lines hp hp'
  rw [show (4.85 : ℝ) = 485 / 100 by norm_num, div_div_eq_mul_div]
  rcases le_total p 0.85 with hl | hh
  · have ht : 1.70 ≤ t := le_min (by norm_num) (by linarith only [hl])
    have hlow : m ≤ 1.765 - 1.152 * p := by
      unfold m B
      rcases le_total 0 C with h | h
      · rw [abs_of_nonneg h]
        unfold C
        linarith only [hp, sq_nonneg p]
      · rw [abs_of_nonpos h]
        unfold C
        linarith only [hl, sq_nonneg (p - 0.85)]
    have hline : 1.86 * p - 1.02 ≤ (0.8 + 0.75 * t) * u :=
      h₁.trans (mul_le_mul_of_nonneg_right (by linarith only [ht]) hu)
    linarith only [hbase, hline, pow_le_pow_left₀ hm hlow 2,
      sq_nonneg (2 * (2003499 / 1212500) * p - 542117 / 242500)]
  · have ht : 1.38 ≤ t := le_min (by norm_num) (by linarith only [hp'])
    have hhigh : m ≤ 0.90 := by
      unfold m C B
      rw [abs_of_nonpos (by linarith only [hh] : 5.64 - 6.70 * p ≤ 0)]
      linarith only [hp', pow_le_pow_left₀ (by norm_num) hh 2]
    have hline : 3.6 * p - 2.47 ≤ (0.8 + 0.75 * t) * u :=
      h₂.trans (mul_le_mul_of_nonneg_right (by linarith only [ht]) hu)
    linarith only [hbase, hline, pow_le_pow_left₀ hm hhigh 2, hh, sq_nonneg (p - 0.85)]

end HarmonicMap
