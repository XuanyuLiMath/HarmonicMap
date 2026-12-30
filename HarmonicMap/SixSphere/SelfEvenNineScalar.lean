module

public import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity

/-!
# Scalar estimate for the angular-linear quadratic

III.3C.3, `main.tex` lines 12534–12592. Bound the mixed term in the
numerator by writing r as (r + 2.416m) − 2.416m. After clearing the
positive denominator the lower endpoint in r suffices, and the remaining
quadratic is bounded below by its chord in m.
-/

public section

namespace HarmonicMap

private theorem even_nine_numerator {m d q r : ℝ} (hm : 0 ≤ m)
    (hd : 38.18 ≤ d) (hd' : d ≤ 41.34) (hq : 49.47 ≤ q) (hq' : q ≤ 49.48)
    (hr : |r| ≤ 2.416 * m) :
    let D := -d / 6 - q * r
    let S := 7 * d ^ 2 / 6 + 7 * m ^ 2 * q ^ 2
    2 / 143 * S + (16 / 143 - 8 / 121) * (D ^ 2 + d ^ 2) / 2 +
      (8 / 143 - 8 / 121) * D * d + (430 + 84 * (16 * (2 * 2 + 7) / 9) ^ 2 / 143) * m ^ 2 ≤
      71 + 37 * r + 9 * m + 1222 * m ^ 2 := by
  intro D S
  have hd₀ : 0 ≤ d := by linarith only [hd]
  have hq₀ : 0 ≤ q := by linarith only [hq]
  have h₁ : 1888 ≤ q * d := by
    linarith only [mul_le_mul hq hd (by norm_num : (0 : ℝ) ≤ 38.18) hq₀]
  have h₂ : q * d ≤ 2050 := by
    linarith only [mul_le_mul hq' hd' hd₀ (by norm_num : (0 : ℝ) ≤ 49.48)]
  have hr₀ : 0 ≤ r + 2.416 * m := by linarith only [(abs_le.mp hr).1]
  have hcross : q * d * r ≤ 2050 * r + 162 * (2.416 * m) := by
    linarith only [mul_le_mul_of_nonneg_right h₂ hr₀,
      mul_le_mul_of_nonneg_right h₁ (show 0 ≤ 2.416 * m by positivity)]
  have hd₂ := pow_le_pow_left₀ hd₀ hd' 2
  have hq₂ := pow_le_pow_left₀ hq₀ hq' 2
  have hr₂ : r ^ 2 ≤ (2.416 * m) ^ 2 := by
    simpa only [sq_abs] using pow_le_pow_left₀ (abs_nonneg r) hr 2
  have hqr := mul_le_mul hq₂ hr₂ (sq_nonneg _) (sq_nonneg _)
  have hqm := mul_le_mul_of_nonneg_right hq₂ (sq_nonneg m)
  unfold D S
  linarith only [hcross, hd₂, hqr, hqm, hr₀, hm, sq_nonneg m]

/-- The net coefficient of a single angular-linear column in (RE9). -/
theorem self_even_nine_scalar {m d q r ℓ : ℝ} (hm : 0 ≤ m) (hm' : m ≤ 0.243)
    (hd : 38.18 ≤ d) (hd' : d ≤ 41.34) (hq : 49.47 ≤ q) (hq' : q ≤ 49.48)
    (hr : |r| ≤ 2.416 * m) (hl : 0 ≤ ℓ) :
    let D := -d / 6 - q * r
    let S := 7 * d ^ 2 / 6 + 7 * m ^ 2 * q ^ 2
    let N := 2 / 143 * S + (16 / 143 - 8 / 121) * (D ^ 2 + d ^ 2) / 2 +
      (8 / 143 - 8 / 121) * D * d + (430 + 84 * (16 * (2 * 2 + 7) / 9) ^ 2 / 143) * m ^ 2
    8.88 * (1 - m) ≤ 9.8563 + 14.295 * ((7 - ℓ) / 6 + ℓ + r) / 2 -
      276 / 77 * (5 / 12) + 36 / 11 * r - N / (27.636 + 20.5 * m) := by
  intro D S N
  have hK : 0 < 27.636 + 20.5 * m := by positivity
  have hN : N ≤ 71 + 37 * r + 9 * m + 1222 * m ^ 2 :=
    even_nine_numerator hm hd hd' hq hq' hr
  have hr₀ : 0 ≤ r + 2.416 * m := by linarith only [(abs_le.mp hr).1]
  have hlin : 0 ≤ (14.295 / 2 + 36 / 11) * (27.636 + 20.5 * m) - 37 := by
    linarith only [hm]
  rw [le_sub_comm, div_le_iff₀ hK]
  refine hN.trans ?_
  linarith only [mul_nonneg hr₀ hlin, mul_nonneg hl hK.le,
    mul_nonneg hm (sub_nonneg.mpr hm'), hm, hm']

end HarmonicMap
