module

public import HarmonicMap.Defs.SelfLY
import Mathlib.Tactic.Convert
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Potential bound for row 4 of (EV7)

III.6C.3 of `main.tex`. The degree-24 coefficients below
include their binomial factors. The minimum normalized
coefficient is attained at index 15.
-/

public section

namespace HarmonicMap

/-- The polynomial bound for row 4 of the six-entry table, after summing both directions. -/
theorem self_ly_skew {r : ℝ} (hr : 0 ≤ r) (hr' : r ≤ 1) :
    (selfLWPrice 1 0 4 0 5 0 10 0 r + 18 * selfLWPrice 1 0 (-1) 0 0 0 0 0 r) / 1200 +
      0.60 * selfLGL (1 - r ^ 2) ≤ selfLYSkew (1 - r ^ 2) := by
  have hs := sub_nonneg.mpr hr'
  apply sub_nonneg.mp
  unfold selfLWPrice selfLWPotential selfLWJ selfLWC selfLWCPrime selfLWD selfLWDPrime
    selfLWNu selfLWNuPrime selfLWA selfLWAPrime selfLWH selfLWHPrime selfLGC selfLGPrime
    selfLAUB selfLAUV selfOCFiveMB selfOCFiveMV selfLGL selfLYSkew
  convert (show (0 : ℝ) ≤
      (2856750066270000 * (1 - r) ^ 24 +
        71292240105000000 * r * (1 - r) ^ 23 +
        830758360020084900 * r ^ 2 * (1 - r) ^ 22 +
        6019790513007984000 * r ^ 3 * (1 - r) ^ 21 +
        30447727577881764097 * r ^ 4 * (1 - r) ^ 20 +
        114293417480532625940 * r ^ 5 * (1 - r) ^ 19 +
        330233087756651194894 * r ^ 6 * (1 - r) ^ 18 +
        751170286493837226132 * r ^ 7 * (1 - r) ^ 17 +
        1363381491692559930165 * r ^ 8 * (1 - r) ^ 16 +
        1987996802714371399440 * r ^ 9 * (1 - r) ^ 15 +
        2332784455858047898116 * r ^ 10 * (1 - r) ^ 14 +
        2200089762723719655816 * r ^ 11 * (1 - r) ^ 13 +
        1671207118946306826969 * r ^ 12 * (1 - r) ^ 12 +
        1050599922857797554188 * r ^ 13 * (1 - r) ^ 11 +
        608085389988648224446 * r ^ 14 * (1 - r) ^ 10 +
        394762396277744749652 * r ^ 15 * (1 - r) ^ 9 +
        299058410284777016115 * r ^ 16 * (1 - r) ^ 8 +
        216119324191564969272 * r ^ 17 * (1 - r) ^ 7 +
        126695836607783274156 * r ^ 18 * (1 - r) ^ 6 +
        56240743177779754080 * r ^ 19 * (1 - r) ^ 5 +
        18160486203758627526 * r ^ 20 * (1 - r) ^ 4 +
        4052879339607687768 * r ^ 21 * (1 - r) ^ 3 +
        568824071348464960 * r ^ 22 * (1 - r) ^ 2 +
        40426188815596208 * r ^ 23 * (1 - r) +
        600101034626152 * r ^ 24) /
        13440000000000 by positivity) using 1
  ring

end HarmonicMap
