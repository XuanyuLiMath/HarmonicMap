module

public import HarmonicMap.Defs.SelfLY
import Mathlib.Tactic.Convert
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Potential bound for row 2 of (EV7)

III.6C.3 of `main.tex`. The degree-24 coefficients below
include their binomial factors. The minimum normalized
coefficient is attained at index 16.
-/

public section

namespace HarmonicMap

/-- The polynomial bound for row 2 of the six-entry table, after summing both directions. -/
theorem self_ly_lower {r : ℝ} (hr : 0 ≤ r) (hr' : r ≤ 1) :
    (selfLWPrice 1 1 12 0 7 1 14 (-2) r) / 2880 +
      0.49 * selfLGL (1 - r ^ 2) ≤ selfLYLower (1 - r ^ 2) := by
  have hs := sub_nonneg.mpr hr'
  apply sub_nonneg.mp
  unfold selfLWPrice selfLWPotential selfLWJ selfLWC selfLWCPrime selfLWD selfLWDPrime
    selfLWNu selfLWNuPrime selfLWA selfLWAPrime selfLWH selfLWHPrime selfLGC selfLGPrime
    selfLAUB selfLAUV selfOCFiveMB selfOCFiveMV selfLGL selfLYLower
  convert (show (0 : ℝ) ≤
      (5502111214291200000000000000 * (1 - r) ^ 24 +
        123174474239730926160000000000 * r * (1 - r) ^ 23 +
        1308046774029620812846628250000 * r ^ 2 * (1 - r) ^ 22 +
        8760650951779019271229021500000 * r ^ 3 * (1 - r) ^ 21 +
        41500806068980023248635709365000 * r ^ 4 * (1 - r) ^ 20 +
        147820765395300061598139233300000 * r ^ 5 * (1 - r) ^ 19 +
        410872830923202377574532386090575 * r ^ 6 * (1 - r) ^ 18 +
        913096211530250957040092291830350 * r ^ 7 * (1 - r) ^ 17 +
        1649644017349566930843159758728635 * r ^ 8 * (1 - r) ^ 16 +
        2452088828171551769056997119199760 * r ^ 9 * (1 - r) ^ 15 +
        3027504002093473123965738521129082 * r ^ 10 * (1 - r) ^ 14 +
        3133388500061554358344481131681548 * r ^ 11 * (1 - r) ^ 13 +
        2749651238379964324418752743117942 * r ^ 12 * (1 - r) ^ 12 +
        2080196491260079854524254128692888 * r ^ 13 * (1 - r) ^ 11 +
        1388996847920439911201880235073224 * r ^ 14 * (1 - r) ^ 10 +
        840076774168997058801911956619584 * r ^ 15 * (1 - r) ^ 9 +
        466865690992632012438887243384040 * r ^ 16 * (1 - r) ^ 8 +
        235604028086254638589334750725056 * r ^ 17 * (1 - r) ^ 7 +
        104021295410469680313840546255456 * r ^ 18 * (1 - r) ^ 6 +
        38262297948581810078482127962560 * r ^ 19 * (1 - r) ^ 5 +
        11140013240263144539851492787744 * r ^ 20 * (1 - r) ^ 4 +
        2427431022855666357363881005440 * r ^ 21 * (1 - r) ^ 3 +
        367514938878201243653821660288 * r ^ 22 * (1 - r) ^ 2 +
        34092012952405141744592844800 * r ^ 23 * (1 - r) +
        1438881283687928411149520000 * r ^ 24) /
        20643840000000000000000000 by positivity) using 1
  ring

end HarmonicMap
