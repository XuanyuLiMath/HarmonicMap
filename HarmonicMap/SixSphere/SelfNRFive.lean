module

public import HarmonicMap.Defs.SelfNR
import Mathlib.Tactic.Linarith

/-!
# The direct and ordered terms at degree 5

III.7B.7 of `main.tex`. Combine both appearances of each diagonal
product before applying its endpoints.
-/

open Set

public section

namespace HarmonicMap

local notation "𝓡" => (ℝ × ℝ × ℝ)
local notation "𝓒" => (ℝ × ℝ × ℝ × ℝ)

/-- Matrix bounds (FI15–16) at degree 5. -/
theorem self_nr_five {x : 𝓡} {y : ℝ} {R U A B N V D : 𝓒}
    (hx : selfNFWithin x 23.5 24.5 16.11 17.11 1.52 2.52)
    (hy : y ∈ Icc 2.3 3.3)
    (hR : selfNRWithin R (-4.271)
      (-0.8416) (-1.4732) (-0.2767) (-10.2415) (-5.6985) (-1.0162) (-0.1664))
    (hU : selfNRWithin U (-5.9829) 1.5871 1.9705 20.6602 (-14.9648) (-6.5783) 4.9369 19.4412)
    (hA : selfNRWithin A (-73.4223)
      (-28.95) (-26.9967) (-0.8263) (-16.8979) (-8.0375) 0.2774 6.2011)
    (hB : selfNRWithin B (-6.8032)
      39.2676 (-143.516) (-61.5953) (-113.2312) (-35.226) (-74.208) (-1.6415))
    (hN : selfNRWithin N (-6.9684)
      (-2.3851) (-2.2686) (-0.455) (-9.861) (-5.592) (-1.5553) (-0.2615))
    (hV : selfNRWithin V (-10.2621) 0.4439 4.4082 32.4288 (-14.012) (-5.055) 4.9802 25.5042)
    (hD : selfNRWithin D (-3.944)
      21.7878 (-62.4768) (-21.2541) (-33.2201) (-9.1738) (-20.3929) 2.0449) :
    selfNFWithin (selfNRA x R) 19.1 23.8 4.2 11.3 0.4 2.5 ∧
    selfNRWithin (selfNRF U A B) (-17.4) (-1.5) 1 26.6 (-16.5) 1.1 4.9 24.2 ∧
    selfNFWithin (selfNRW A B) (-6.5) (-0.7) (-14.5) (-4.6) (-3.2) 0.6 ∧
    selfNRSkew y N ∈ Icc 5.4 13 ∧
    selfNRWithin (selfNRSkewF V D) (-1) 12.7 (-36.5) (-3.7) (-2.8) 12.5 (-28) (-4.5) := by
  dsimp only [selfNFWithin, selfNRA, selfNRSkew, selfNRWithin, selfNRF, selfNRW, selfNRSkewF]
  refine ⟨⟨?_, ?_, ?_⟩, ⟨?_, ?_, ?_, ?_⟩, ⟨?_, ?_, ?_⟩, ?_, ?_, ?_, ?_, ?_⟩
  · constructor <;> linarith only [hx.1.1, hx.1.2, hR.1.1, hR.1.2]
  · constructor <;> linarith only [hx.2.1.1, hx.2.1.2, hR.2.1.1, hR.2.1.2, hR.2.2.1.1, hR.2.2.1.2]
  · constructor <;> linarith only [hx.2.2.1, hx.2.2.2, hR.2.2.2.1, hR.2.2.2.2]
  · constructor <;> linarith only [hU.1.1, hU.1.2, hA.1.1, hA.1.2, hB.1.1, hB.1.2]
  · constructor <;> linarith only
      [hU.2.1.1, hU.2.1.2, hA.2.1.1, hA.2.1.2, hA.2.2.1.1, hA.2.2.1.2,
        hB.2.1.1, hB.2.1.2, hB.2.2.1.1, hB.2.2.1.2]
  · constructor <;> linarith only
      [hU.2.2.1.1, hU.2.2.1.2, hA.2.1.1, hA.2.1.2, hA.2.2.1.1, hA.2.2.1.2,
        hB.2.1.1, hB.2.1.2, hB.2.2.1.1, hB.2.2.1.2]
  · constructor <;> linarith only
      [hU.2.2.2.1, hU.2.2.2.2, hA.2.2.2.1, hA.2.2.2.2, hB.2.2.2.1, hB.2.2.2.2]
  · constructor <;> linarith only [hA.1.1, hA.1.2, hB.1.1, hB.1.2]
  · constructor <;> linarith only
      [hA.2.1.1, hA.2.1.2, hA.2.2.1.1, hA.2.2.1.2, hB.2.1.1, hB.2.1.2, hB.2.2.1.1, hB.2.2.1.2]
  · constructor <;> linarith only [hA.2.2.2.1, hA.2.2.2.2, hB.2.2.2.1, hB.2.2.2.2]
  · constructor <;> linarith only [hy.1, hy.2, hN.2.1.1, hN.2.1.2, hN.2.2.1.1, hN.2.2.1.2]
  · constructor <;> linarith only [hV.1.1, hV.1.2, hD.1.1, hD.1.2]
  · constructor <;> linarith only [hV.2.1.1, hV.2.1.2, hD.2.1.1, hD.2.1.2, hD.2.2.1.1, hD.2.2.1.2]
  · constructor <;> linarith only
      [hV.2.2.1.1, hV.2.2.1.2, hD.2.1.1, hD.2.1.2, hD.2.2.1.1, hD.2.2.1.2]
  · constructor <;> linarith only [hV.2.2.2.1, hV.2.2.2.2, hD.2.2.2.1, hD.2.2.2.2]

end HarmonicMap
