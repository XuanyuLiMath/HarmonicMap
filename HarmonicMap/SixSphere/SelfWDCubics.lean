module

public import HarmonicMap.Defs.SelfWDPair
public import HarmonicMap.SixSphere.SelfWDEarly
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity

/-!
# The first three rows of (WJ3) pay for both adjacent interactions

III.4E.4 of `main.tex`. In each cubic the four integers
include the binomial factors and a common denominator.
-/

public section

namespace HarmonicMap

private theorem wd_cubic_first_even (t : ℝ) (ht : 0 ≤ t) (ht' : t ≤ 1) :
    0 ≤ (12.35 + 7.5 * (7396 * t / 3844)) *
      (11.26 + 2.35 + (28 + 0.74 * 7396 / 3844 - 5 * 7396 / (96 * 12)) * t + 11 * t ^ 2) -
        0.05625 * 7396 * t := by
  have hu : 0 ≤ 1 - t := sub_nonneg.mpr ht'
  have hp : 0 ≤ 67058773345512 * (1 - t) ^ 3 + 100363375693983 * t * (1 - t) ^ 2 +
      38338018783980 * t ^ 2 * (1 - t) + 68361740395509 * t ^ 3 := by positivity
  apply nonneg_of_mul_nonneg_left _ (by norm_num : (0 : ℝ) < 398961072000)
  refine hp.trans_eq ?_
  ring

private theorem wd_cubic_first_odd (t : ℝ) (ht : 0 ≤ t) (ht' : t ≤ 1) :
    0 ≤ (12.35 + 29.5 * (7396 * t / 3844)) *
      (9 + 2.35 + (66 + 6 * 7396 / 3844 - 5 * 7396 / (96 * 5)) * t + 0 * t ^ 2) -
        0.05625 * 7396 * t := by
  have hu : 0 ≤ 1 - t := sub_nonneg.mpr ht'
  have hp : 0 ≤ 932056181082 * (1 - t) ^ 3 + 4354759411581 * t * (1 - t) ^ 2 +
      6103021347066 * t ^ 2 * (1 - t) + 2680318116567 * t ^ 3 := by positivity
  apply nonneg_of_mul_nonneg_left _ (by norm_num : (0 : ℝ) < 6649351200)
  refine hp.trans_eq ?_
  ring

/-- Both (4E.1) inequalities on the first (WJ3) interval. -/
theorem self_wd_cubic_first {r N σ P E O : ℝ} (hN : 0 ≤ N) (hP : P ≤ 1)
    (hA : N ≤ 3844 * σ) (hB : N ≤ 7396 * P)
    (hg : 0.74 ≤ 12 / r ^ 2 - 11.26) (hg' : 6 ≤ 8 / r ^ 2 - 2)
    (hE : 11.26 + 28 * P + 11 * P ^ 2 ≤ E) (hO : 9 + 66 * P ≤ O) :
    selfWDPair r N σ E O 5 12 := by
  constructor
  · exact self_wd_early hN hP (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) (by norm_num) hA hB hg hE wd_cubic_first_even
  · have hO' : 9 + 66 * P + 0 * P ^ 2 ≤ O := by simpa only [zero_mul, add_zero] using hO
    exact self_wd_early hN hP (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) (by norm_num) hA hB hg' hO' wd_cubic_first_odd

private theorem wd_cubic_second_even (t : ℝ) (ht : 0 ≤ t) (ht' : t ≤ 1) :
    0 ≤ (12.35 + 7.5 * (6100 * t / 3500)) *
      (11.26 + 2.35 + (26 + 0.74 * 6100 / 3500 - 5 * 6100 / (96 * 12)) * t + 11 * t ^ 2) -
        0.05625 * 6100 * t := by
  have hu : 0 ≤ 1 - t := sub_nonneg.mpr ht'
  have hp : 0 ≤ 17789957640 * (1 - t) ^ 3 + 36946710591 * t * (1 - t) ^ 2 +
      36028092432 * t ^ 2 * (1 - t) + 32089619481 * t ^ 3 := by positivity
  apply nonneg_of_mul_nonneg_left _ (by norm_num : (0 : ℝ) < 105840000)
  refine hp.trans_eq ?_
  ring

private theorem wd_cubic_second_odd (t : ℝ) (ht : 0 ≤ t) (ht' : t ≤ 1) :
    0 ≤ (12.35 + 29.5 * (6100 * t / 3500)) *
      (9 + 2.35 + (60 + 6 * 6100 / 3500 - 5 * 6100 / (96 * 5)) * t + 0 * t ^ 2) -
        0.05625 * 6100 * t := by
  have hu : 0 ≤ 1 - t := sub_nonneg.mpr ht'
  have hp : 0 ≤ 49452858 * (1 - t) ^ 3 + 263312553 * t * (1 - t) ^ 2 +
      503706078 * t ^ 2 * (1 - t) + 289846383 * t ^ 3 := by positivity
  apply nonneg_of_mul_nonneg_left _ (by norm_num : (0 : ℝ) < 352800)
  refine hp.trans_eq ?_
  ring

/-- Both (4E.1) inequalities on the second (WJ3) interval. -/
theorem self_wd_cubic_second {r N σ P E O : ℝ} (hN : 0 ≤ N) (hP : P ≤ 1)
    (hA : N ≤ 3500 * σ) (hB : N ≤ 6100 * P)
    (hg : 0.74 ≤ 12 / r ^ 2 - 11.26) (hg' : 6 ≤ 8 / r ^ 2 - 2)
    (hE : 11.26 + 26 * P + 11 * P ^ 2 ≤ E) (hO : 9 + 60 * P ≤ O) :
    selfWDPair r N σ E O 5 12 := by
  constructor
  · exact self_wd_early hN hP (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) (by norm_num) hA hB hg hE wd_cubic_second_even
  · have hO' : 9 + 60 * P + 0 * P ^ 2 ≤ O := by simpa only [zero_mul, add_zero] using hO
    exact self_wd_early hN hP (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) (by norm_num) hA hB hg' hO' wd_cubic_second_odd

private theorem wd_cubic_third_even (t : ℝ) (ht : 0 ≤ t) (ht' : t ≤ 1) :
    0 ≤ (12.35 + 7.5 * (2750 * t / 1850)) *
      (4.8 + 2.35 + (13.6 + 0.74 * 2750 / 1850 - 5 * 2750 / (96 * 9)) * t + 14.68 * t ^ 2) -
        0.05625 * 2750 * t := by
  have hu : 0 ≤ 1 - t := sub_nonneg.mpr ht'
  have hp : 0 ≤ 2117140740 * (1 - t) ^ 3 + 4194255765 * t * (1 - t) ^ 2 +
      6059293908 * t ^ 2 * (1 - t) + 7906142883 * t ^ 3 := by positivity
  apply nonneg_of_mul_nonneg_left _ (by norm_num : (0 : ℝ) < 23976000)
  refine hp.trans_eq ?_
  ring

private theorem wd_cubic_third_odd (t : ℝ) (ht : 0 ≤ t) (ht' : t ≤ 1) :
    0 ≤ (12.35 + 29.5 * (2750 * t / 1850)) *
      (9 + 2.35 + (34 + 6 * 2750 / 1850 - 5 * 2750 / (96 * 3.65)) * t + 0 * t ^ 2) -
        0.05625 * 2750 * t := by
  have hu : 0 ≤ 1 - t := sub_nonneg.mpr ht'
  have hp : 0 ≤ 50430308877 * (1 - t) ^ 3 + 291044564211 * t * (1 - t) ^ 2 +
      488825129541 * t ^ 2 * (1 - t) + 248210874207 * t ^ 3 := by positivity
  apply nonneg_of_mul_nonneg_left _ (by norm_num : (0 : ℝ) < 359773200)
  refine hp.trans_eq ?_
  ring

/-- Both (4E.1) inequalities on the third (WJ3) interval. -/
theorem self_wd_cubic_third {r N σ P E O : ℝ} (hN : 0 ≤ N) (hP : P ≤ 1)
    (hA : N ≤ 1850 * σ) (hB : N ≤ 2750 * P)
    (hg : 0.74 ≤ 12 / r ^ 2 - 11.26) (hg' : 6 ≤ 8 / r ^ 2 - 2)
    (hE : 4.8 + 13.6 * P + 14.68 * P ^ 2 ≤ E) (hO : 9 + 34 * P ≤ O) :
    selfWDPair r N σ E O 3.65 9 := by
  constructor
  · exact self_wd_early hN hP (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) (by norm_num) hA hB hg hE wd_cubic_third_even
  · have hO' : 9 + 34 * P + 0 * P ^ 2 ≤ O := by simpa only [zero_mul, add_zero] using hO
    exact self_wd_early hN hP (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) (by norm_num) hA hB hg' hO' wd_cubic_third_odd

end HarmonicMap
