module

public import HarmonicMap.Defs.SelfLG
import Mathlib.Tactic.Convert
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# The symmetric potential in (EV2)

III.6B.1 and III.6C.1 of `main.tex`. The degree-twenty-four Bernstein
coefficients are given with the binomial factor included. The
smallest normalized coefficient is at index 12.
-/

public section

namespace HarmonicMap

/-- The symmetric row of (EV2) after applying (6B.1). -/
theorem self_lg_sym {r : ℝ} (hr : 0 ≤ r) (hr' : r ≤ 1) :
    selfLGPrice 1 0 (-1) 2 144 r + 0.2 * selfLGL (1 - r ^ 2) ≤
      selfLGSym (1 - r ^ 2) := by
  have hs := sub_nonneg.mpr hr'
  apply sub_nonneg.mp
  unfold selfLGPrice selfLGPotential selfLGC selfLGPrime selfLGL selfLGSym
    selfLAUB selfLAUV selfOCFiveMB selfOCFiveMV
  convert (show (0 : ℝ) ≤
      (67786860330000 * (1 - r) ^ 24 +
        1626884647920000 * r * (1 - r) ^ 23 +
        18271168629504600 * r ^ 2 * (1 - r) ^ 22 +
        127564499233261200 * r ^ 3 * (1 - r) ^ 21 +
        620298379874750863 * r ^ 4 * (1 - r) ^ 20 +
        2230171602081969260 * r ^ 5 * (1 - r) ^ 19 +
        6142664094030645626 * r ^ 6 * (1 - r) ^ 18 +
        13260368526130796028 * r ^ 7 * (1 - r) ^ 17 +
        22818976458127148535 * r ^ 8 * (1 - r) ^ 16 +
        31893824538893661360 * r ^ 9 * (1 - r) ^ 15 +
        37453707173178526164 * r ^ 10 * (1 - r) ^ 14 +
        39597609854023561464 * r ^ 11 * (1 - r) ^ 13 +
        41702403688390801851 * r ^ 12 * (1 - r) ^ 12 +
        46048405224582823652 * r ^ 13 * (1 - r) ^ 11 +
        49995247166721415834 * r ^ 14 * (1 - r) ^ 10 +
        48210748465725012508 * r ^ 15 * (1 - r) ^ 9 +
        38646747759110757585 * r ^ 16 * (1 - r) ^ 8 +
        24897086652793605288 * r ^ 17 * (1 - r) ^ 7 +
        12611957331443758224 * r ^ 18 * (1 - r) ^ 6 +
        4908584459253473520 * r ^ 19 * (1 - r) ^ 5 +
        1419192536723472054 * r ^ 20 * (1 - r) ^ 4 +
        288273464866707672 * r ^ 21 * (1 - r) ^ 3 +
        37078368725327440 * r ^ 22 * (1 - r) ^ 2 +
        2369190222622832 * r ^ 23 * (1 - r) +
        21450638976008 * r ^ 24) /
        1612800000000 by positivity) using 1
  ring

end HarmonicMap
