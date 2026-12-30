module

public import HarmonicMap.Defs.SelfNR
import Mathlib.Tactic.Linarith

/-!
# The direct and ordered terms at degree 3

III.7B.7 of `main.tex`. Combine both appearances of each diagonal
product before applying its endpoints.
-/

open Set

public section

namespace HarmonicMap

local notation "𝓡" => (ℝ × ℝ × ℝ)
local notation "𝓒" => (ℝ × ℝ × ℝ × ℝ)

/-- Matrix bounds (FI15–16) at degree 3. -/
theorem self_nr_three {x : 𝓡} {y : ℝ} {R U A B N V D : 𝓒}
    (hx : selfNFWithin x (-7.9) (-6.9) 25.96 26.96 18 19)
    (hy : y ∈ Icc 51.16 52.16)
    (hR : selfNRWithin R (-11.1974)
      (-5.7623) (-6.1275) (-2.344) 17.2475 28.5044 (-4.3032) 0.3549)
    (hU : selfNRWithin U (-34.1731)
      (-14.0755) 35.9104 93.6302 (-18.3713) 6.4136 (-1.6719) 69.0919)
    (hA : selfNRWithin A 105.7888
      216.8664 (-207.2521) (-111.5211) 69.8915 134.3329 (-21.7865) 19.9877)
    (hB : selfNRWithin B (-134.7903)
      (-82.4658) (-408.7581) (-275.026) 5.5613 189.3449 (-556.314) (-253.567))
    (hN : selfNRWithin N (-11.3454)
      (-5.3533) (-8.5477) (-3.6098) 9.6639 16.399 (-5.8539) (-1.6147))
    (hV : selfNRWithin V (-46.8712)
      (-20.7494) 55.7328 131.0935 (-28.5096) (-6.55) 27.7993 92.1717)
    (hD : selfNRWithin D (-99.938)
      (-59.0405) (-264.1248) (-173.2913) (-13.5691) 38.9932 (-186.3139) (-91.1074)) :
    selfNFWithin (selfNRA x R) (-19.2) (-12.5) 36.9 53.3 13.5 19.5 ∧
    selfNRWithin (selfNRF U A B) (-17.2) 20.1 46 129 (-50) 2.5 8 101 ∧
    selfNFWithin (selfNRW A B) 3 15 (-29) (-1) (-26) (-8) ∧
    selfNRSkew y N ∈ Icc 26 39.2 ∧
    selfNRWithin (selfNRSkewF V D) 10 42 (-130) (-43) (-28) 8 (-112) (-36) := by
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
