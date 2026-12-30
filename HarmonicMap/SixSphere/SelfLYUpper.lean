module

public import HarmonicMap.Defs.SelfLY
import Mathlib.Tactic.Convert
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Potential bound for row 3 of (EV7)

III.6C.3 of `main.tex`. The degree-24 coefficients below
include their binomial factors. The minimum normalized
coefficient is attained at index 24.
-/

public section

namespace HarmonicMap

/-- The polynomial bound for row 3 of the six-entry table, after summing both directions. -/
theorem self_ly_upper {r : ℝ} (hr : 0 ≤ r) (hr' : r ≤ 1) :
    (9 * selfLWPrice 1 (1 / 45) 0 (20 / 45) (-1) (1 / 5) (-2) (-0.4) r +
      2 * selfLWPrice 1 (-1 / 9) (-3) (-5 / 9) 2 (-2 / 3) 4 (4 / 3) r) / 960 +
      0.63 * selfLGL (1 - r ^ 2) ≤ selfLYUpper (1 - r ^ 2) := by
  have hs := sub_nonneg.mpr hr'
  apply sub_nonneg.mp
  unfold selfLWPrice selfLWPotential selfLWJ selfLWC selfLWCPrime selfLWD selfLWDPrime
    selfLWNu selfLWNuPrime selfLWA selfLWAPrime selfLWH selfLWHPrime selfLGC selfLGPrime
    selfLAUB selfLAUV selfOCFiveMB selfOCFiveMV selfLGL selfLYUpper
  convert (show (0 : ℝ) ≤
      (11586841978080000000000000000 * (1 - r) ^ 24 +
        339079972546720258800000000000 * r * (1 - r) ^ 23 +
        4453231635669969431471526750000 * r ^ 2 * (1 - r) ^ 22 +
        35538210067189837369836853500000 * r ^ 3 * (1 - r) ^ 21 +
        195245215310488379389246929672500 * r ^ 4 * (1 - r) ^ 20 +
        789848431667722836853144973225000 * r ^ 5 * (1 - r) ^ 19 +
        2451135244589639965670933506324925 * r ^ 6 * (1 - r) ^ 18 +
        5992224982951941212464062643893650 * r ^ 7 * (1 - r) ^ 17 +
        11748180961422377521124858097968265 * r ^ 8 * (1 - r) ^ 16 +
        18704651115975034695214039375583640 * r ^ 9 * (1 - r) ^ 15 +
        24421396516068174454933402832440998 * r ^ 10 * (1 - r) ^ 14 +
        26413953051602861841996569750502572 * r ^ 11 * (1 - r) ^ 13 +
        24029334421814290138245889626404038 * r ^ 12 * (1 - r) ^ 12 +
        18888161200928388880250876076955832 * r ^ 13 * (1 - r) ^ 11 +
        13385362436140348957354573040053336 * r ^ 14 * (1 - r) ^ 10 +
        8940761568276396528303358295885376 * r ^ 15 * (1 - r) ^ 9 +
        5688451590136886050452699739867560 * r ^ 16 * (1 - r) ^ 8 +
        3307192693050527486289493768587584 * r ^ 17 * (1 - r) ^ 7 +
        1643262213037039484553969433089184 * r ^ 18 * (1 - r) ^ 6 +
        654951550541158489033742783099840 * r ^ 19 * (1 - r) ^ 5 +
        197697012329687450304910104227616 * r ^ 20 * (1 - r) ^ 4 +
        42281373529156046432139304460160 * r ^ 21 * (1 - r) ^ 3 +
        5767335534480041627499130882432 * r ^ 22 * (1 - r) ^ 2 +
        400017149169889370703161267200 * r ^ 23 * (1 - r) +
        5510851033970747313019280000 * r ^ 24) /
        172032000000000000000000000 by positivity) using 1
  ring

end HarmonicMap
