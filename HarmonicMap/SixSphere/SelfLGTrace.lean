module

public import HarmonicMap.Defs.SelfLG
import Mathlib.Tactic.Convert
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# The trace potential in (EV2)

III.6B.1 and III.6C.1 of `main.tex`. The degree-twenty-four Bernstein
coefficients are given with the binomial factor included. The
smallest normalized coefficient is at index 16.
-/

public section

namespace HarmonicMap

/-- The trace row of (EV2) after applying (6B.1). -/
theorem self_lg_trace {r : ℝ} (hr : 0 ≤ r) (hr' : r ≤ 1) :
    selfLGPrice 1 6 5 (-10) 720 r + 1 * selfLGL (1 - r ^ 2) ≤
      selfLGTrace (1 - r ^ 2) := by
  have hs := sub_nonneg.mpr hr'
  apply sub_nonneg.mp
  unfold selfLGPrice selfLGPotential selfLGC selfLGPrime selfLGL selfLGTrace
    selfLAUB selfLAUV selfOCFiveMB selfOCFiveMV
  convert (show (0 : ℝ) ≤
      (1788525156330000 * (1 - r) ^ 24 +
        40546405662840000 * r * (1 - r) ^ 23 +
        435717764438739600 * r ^ 2 * (1 - r) ^ 22 +
        2948350739542541400 * r ^ 3 * (1 - r) ^ 21 +
        14073178262226340063 * r ^ 4 * (1 - r) ^ 20 +
        50298068023026429260 * r ^ 5 * (1 - r) ^ 19 +
        139404749355591033626 * r ^ 6 * (1 - r) ^ 18 +
        306029010417773309628 * r ^ 7 * (1 - r) ^ 17 +
        538452369474404996535 * r ^ 8 * (1 - r) ^ 16 +
        762591427309472886960 * r ^ 9 * (1 - r) ^ 15 +
        866442669449853352164 * r ^ 10 * (1 - r) ^ 14 +
        779359976271980479464 * r ^ 11 * (1 - r) ^ 13 +
        538754447229857274651 * r ^ 12 * (1 - r) ^ 12 +
        268200470262770124452 * r ^ 13 * (1 - r) ^ 11 +
        81049719957025901434 * r ^ 14 * (1 - r) ^ 10 +
        6451604040263424508 * r ^ 15 * (1 - r) ^ 9 +
        1262951571671709585 * r ^ 16 * (1 - r) ^ 8 +
        11856794272311050088 * r ^ 17 * (1 - r) ^ 7 +
        14001046007981871624 * r ^ 18 * (1 - r) ^ 6 +
        8972277711887769720 * r ^ 19 * (1 - r) ^ 5 +
        3760389244106418054 * r ^ 20 * (1 - r) ^ 4 +
        1070445822714159672 * r ^ 21 * (1 - r) ^ 3 +
        201566157741153040 * r ^ 22 * (1 - r) ^ 2 +
        22798431988153232 * r ^ 23 * (1 - r) +
        1176709338048008 * r ^ 24) /
        8064000000000 by positivity) using 1
  ring

end HarmonicMap
