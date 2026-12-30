module

public import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum.OfScientific

/-!
# The low quadratic in the even average

III.4B.1, `main.tex` lines 14130–14219. The part proportional to the
trace deficit costs at most 3v². With this cost removed, the two endpoint
values of the mixed coefficient give the reserve for (WR6).
-/

public section

namespace HarmonicMap

private theorem wr_five_correction {D E F h₀ : ℝ}
    (hD : 10.7 ≤ D) (hE : |E| ≤ 96) (hF : 174 ≤ F)
    (hh : 0 ≤ h₀) (hh' : h₀ ≤ 0.021) (b v : ℝ) :
    -3 * v ^ 2 ≤ h₀ * (D * b ^ 2 + E * b * v + F * v ^ 2) := by
  have hd := mul_le_mul_of_nonneg_right hD (sq_nonneg b)
  have hf := mul_le_mul_of_nonneg_right hF (sq_nonneg v)
  have h : -57 * v ^ 2 ≤ D * b ^ 2 + E * b * v + F * v ^ 2 := by
    rcases le_total 0 (b * v) with h | h
    · linarith only [hd, hf, mul_le_mul_of_nonneg_right (abs_le.mp hE).1 h,
        sq_nonneg (b - 4.8 * v), sq_nonneg b, sq_nonneg v]
    · linarith only [hd, hf, mul_le_mul_of_nonpos_right (abs_le.mp hE).2 h,
        sq_nonneg (b + 4.8 * v), sq_nonneg b, sq_nonneg v]
  linarith only [mul_le_mul_of_nonneg_left h hh, mul_le_mul_of_nonneg_right hh' (sq_nonneg v),
    sq_nonneg v]

/-- The low terms of (WR5) pay both the reserved quadratic and the two costs of (WR6). -/
theorem self_wr_five_low {A B C D E F h₀ : ℝ}
    (hA : 1.794 ≤ A) (hB : -5.83 ≤ B) (hB' : B ≤ -5.73) (hC : 107.9 ≤ C)
    (hD : 10.7 ≤ D) (hE : |E| ≤ 96) (hF : 174 ≤ F)
    (hh : 0 ≤ h₀) (hh' : h₀ ≤ 0.021) (b v : ℝ) :
    let Y := 10 * v
    0.405 * b ^ 2 + 39.8 * v ^ 2 + 1.385 * b ^ 2 - 0.578 * b * Y + 0.645 * Y ^ 2 ≤
      A * b ^ 2 + B * b * v + C * v ^ 2 + h₀ * (D * b ^ 2 + E * b * v + F * v ^ 2) := by
  dsimp only
  have ha := mul_le_mul_of_nonneg_right hA (sq_nonneg b)
  have hc := mul_le_mul_of_nonneg_right hC (sq_nonneg v)
  have ht := wr_five_correction hD hE hF hh hh' b v
  rcases le_total 0 (b * v) with h | h
  · linarith only [ha, hc, ht, mul_le_mul_of_nonneg_right hB h,
      sq_nonneg (b - 8 * v), sq_nonneg b, sq_nonneg v]
  · linarith only [ha, hc, ht, mul_le_mul_of_nonpos_right hB' h,
      sq_nonneg (b + 8 * v), sq_nonneg b, sq_nonneg v]

end HarmonicMap
