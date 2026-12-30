module

public import HarmonicMap.Defs.SelfWRSix
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Pointwise multiplier in the even average

III.4B.2, `main.tex` (WR6), lines 14220–14254. Expand the two
quadratic differences directly in the degree-five Bernstein basis.
Each row includes the binomial factor and a common denominator
69117440000. The determinant test applies to the exact integer rows.
-/

public section

namespace HarmonicMap

private theorem wr_six_row (b Y a c d : ℝ) (ha : 0 < a) (hd : c ^ 2 ≤ 4 * a * d) :
    0 ≤ a * b ^ 2 + c * b * Y + d * Y ^ 2 := by
  apply nonneg_of_mul_nonneg_right _ (show 0 < 4 * a by positivity)
  linarith only [sq_nonneg (2 * a * b + c * Y), mul_le_mul_of_nonneg_right hd (sq_nonneg Y)]

private theorem wr_six_sum {x a b c d e f : ℝ} (hx : 0 ≤ x) (hx' : x ≤ 1)
    (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c) (hd : 0 ≤ d) (he : 0 ≤ e) (hf : 0 ≤ f) :
    0 ≤ a * (1 - x) ^ 5 + b * x * (1 - x) ^ 4 + c * x ^ 2 * (1 - x) ^ 3 +
      d * x ^ 3 * (1 - x) ^ 2 + e * x ^ 4 * (1 - x) + f * x ^ 5 := by
  have hy := sub_nonneg.mpr hx'
  positivity

/-- The bound for the pairing alone at the lower endpoint of the interpolation. -/
theorem self_wr_six_dual (b Y x : ℝ) (hx : 0 ≤ x) (hx' : x ≤ 1) :
    selfWRSixW x * selfWRSixA b Y x ^ 2 ≤ 65 * selfWRSixR b Y := by
  have h := wr_six_sum hx hx'
    (wr_six_row b Y 4355747524864 3565596152576 970845548096 (by norm_num) (by norm_num))
    (wr_six_row b Y 9755673703232 1243233297088 13150262026448 (by norm_num) (by norm_num))
    (wr_six_row b Y 17256174793408 (-41679953074528) 39984596058112 (by norm_num) (by norm_num))
    (wr_six_row b Y 45421476704992 (-93599930377672) 51053254579388 (by norm_num) (by norm_num))
    (wr_six_row b Y 56393210089868 (-74975736633788) 29904331743752 (by norm_num) (by norm_num))
    (wr_six_row b Y 22828146018841 (-20733287129206) 6656274968449 (by norm_num) (by norm_num))
  apply sub_nonneg.mp
  apply nonneg_of_mul_nonneg_right _ (show (0 : ℝ) < 69117440000 by norm_num)
  refine h.trans_eq ?_
  dsimp only [selfWRSixA, selfWRSixR, selfWRSixW]
  ring

/-- The six rows for the combined potential and pairing at the upper endpoint. -/
theorem self_wr_six_rows (b Y x : ℝ) (hx : 0 ≤ x) (hx' : x ≤ 1) :
    14 * selfWRSixD b Y x + selfWRSixW x * selfWRSixA b Y x ^ 2 ≤ 105 * selfWRSixR b Y := by
  have h := wr_six_sum hx hx'
    (wr_six_row b Y 21905470596864 (-1015678727424) 1458314348096 (by norm_num) (by norm_num))
    (wr_six_row b Y 76556520935232 (-19843624494912) 18521641354448 (by norm_num) (by norm_num))
    (wr_six_row b Y 106757918649408 (-81684245010528) 56350490442112 (by norm_num) (by norm_num))
    (wr_six_row b Y 88618855600992 (-132904408233672) 72797349763388 (by norm_num) (by norm_num))
    (wr_six_row b Y 53737509881868 (-95012873305788) 43343012271752 (by norm_num) (by norm_num))
    (wr_six_row b Y 17225686610841 (-24964654969206) 9832844168449 (by norm_num) (by norm_num))
  apply sub_nonneg.mp
  apply nonneg_of_mul_nonneg_right _ (show (0 : ℝ) < 69117440000 by norm_num)
  refine h.trans_eq ?_
  dsimp only [selfWRSixA, selfWRSixD, selfWRSixR, selfWRSixW]
  ring

/-- The pointwise bound in (WR6) follows by interpolation in the moment budget. -/
theorem self_wr_six_point (b Y x : ℝ) (hx : 0 ≤ x) (hx' : x ≤ 1)
    (hR : 0 < selfWRSixR b Y) (hR' : selfWRSixR b Y ≤ 1) :
    selfWRSixL b Y x ≤ 5.33 + 2.17 * selfWRSixR b Y := by
  have h₀ := mul_le_mul_of_nonneg_right (self_wr_six_dual b Y x hx hx') (sub_nonneg.mpr hR')
  have h₁ := mul_le_mul_of_nonneg_right (self_wr_six_rows b Y x hx hx') hR.le
  unfold selfWRSixL
  rw [← le_sub_iff_add_le', div_le_iff₀ (by positivity)]
  linarith only [h₀, h₁, mul_nonneg hR.le (sub_nonneg.mpr hR')]

end HarmonicMap
