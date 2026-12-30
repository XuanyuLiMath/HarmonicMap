module

public import HarmonicMap.Defs.SelfLY
import Mathlib.Tactic.Convert
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Potential bound for row 1 of (EV7)

III.6C.3 of `main.tex`. The degree-24 coefficients below
include their binomial factors. The minimum normalized
coefficient is attained at index 24.
-/

public section

namespace HarmonicMap

/-- The polynomial bound for row 1 of the six-entry table, after summing both directions. -/
theorem self_ly_trace {r : ℝ} (hr : 0 ≤ r) (hr' : r ≤ 1) :
    (selfLWPrice 1 0 0 0 1 0 2 0 r) / 144 +
      0.20 * selfLGL (1 - r ^ 2) ≤ selfLYTrace (1 - r ^ 2) := by
  have hs := sub_nonneg.mpr hr'
  apply sub_nonneg.mp
  unfold selfLWPrice selfLWPotential selfLWJ selfLWC selfLWCPrime selfLWD selfLWDPrime
    selfLWNu selfLWNuPrime selfLWA selfLWAPrime selfLWH selfLWHPrime selfLGC selfLGPrime
    selfLAUB selfLAUV selfOCFiveMB selfOCFiveMV selfLGL selfLYTrace
  convert (show (0 : ℝ) ≤
      (101186076330000 * (1 - r) ^ 24 +
        2428465831920000 * r * (1 - r) ^ 23 +
        27727285848864600 * r ^ 2 * (1 - r) ^ 22 +
        200399051691181200 * r ^ 3 * (1 - r) ^ 21 +
        1028887331109950863 * r ^ 4 * (1 - r) ^ 20 +
        3990714020981169260 * r ^ 5 * (1 - r) ^ 19 +
        12137541467648565626 * r ^ 6 * (1 - r) ^ 18 +
        29651792894809196028 * r ^ 7 * (1 - r) ^ 17 +
        59119205318148908535 * r ^ 8 * (1 - r) ^ 16 +
        97217425675492701360 * r ^ 9 * (1 - r) ^ 15 +
        132762437083429726164 * r ^ 10 * (1 - r) ^ 14 +
        151234022111053321464 * r ^ 11 * (1 - r) ^ 13 +
        144178201328311441851 * r ^ 12 * (1 - r) ^ 12 +
        115476958844374183652 * r ^ 13 * (1 - r) ^ 11 +
        78236761591945735834 * r ^ 14 * (1 - r) ^ 10 +
        45419394116137812508 * r ^ 15 * (1 - r) ^ 9 +
        23054469058892517585 * r ^ 16 * (1 - r) ^ 8 +
        10450015901413125288 * r ^ 17 * (1 - r) ^ 7 +
        4247992285580878224 * r ^ 18 * (1 - r) ^ 6 +
        1503541994533793520 * r ^ 19 * (1 - r) ^ 5 +
        435405294928272054 * r ^ 20 * (1 - r) ^ 4 +
        94805654292627672 * r ^ 21 * (1 - r) ^ 3 +
        13860413143247440 * r ^ 22 * (1 - r) ^ 2 +
        1120537672222832 * r ^ 23 * (1 - r) +
        29623218816008 * r ^ 24) /
        1612800000000 by positivity) using 1
  ring

end HarmonicMap
