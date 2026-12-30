module

public import HarmonicMap.Defs.SelfNR
import Mathlib.Tactic.Linarith

/-!
# The direct terms at degree 7

III.7B.7 of `main.tex`. Combine both appearances of each diagonal
product before applying its endpoints.
-/

open Set

public section

namespace HarmonicMap

local notation "𝓡" => (ℝ × ℝ × ℝ)
local notation "𝓒" => (ℝ × ℝ × ℝ × ℝ)

/-- Direct terms at degree seven before the bounds in III.7B.8. -/
theorem self_nr_seven {x : 𝓡} {y : ℝ} {R N : 𝓒}
    (hx : selfNFWithin x 4.392 4.452 3.95 4.01 0.839 0.899)
    (hy : y ∈ Icc (-0.92) (-0.86))
    (hR : selfNRWithin R (-0.5078)
      1.0269 (-0.5244) (-0.1354) (-0.3477) 0.7529 (-0.3808) (-0.1005))
    (hN : selfNRWithin N (-0.8428)
      1.4887 (-0.8057) (-0.2064) (-0.4451) 1.2531 (-0.5651) (-0.1485)) :
    selfNFWithin (selfNRA x R) (-5.5) 5.5 (-4.65) 4.65 (-0.82) 0.82 ∧
    selfNRSkew y N ∈ Icc (-3.1) 3.1 := by
  dsimp only [selfNFWithin, selfNRA, selfNRSkew]
  refine ⟨⟨?_, ?_, ?_⟩, ?_⟩
  · constructor <;> linarith only [hx.1.1, hx.1.2, hR.1.1, hR.1.2]
  · constructor <;> linarith only [hx.2.1.1, hx.2.1.2, hR.2.1.1, hR.2.1.2, hR.2.2.1.1, hR.2.2.1.2]
  · constructor <;> linarith only [hx.2.2.1, hx.2.2.2, hR.2.2.2.1, hR.2.2.2.2]
  · constructor <;> linarith only [hy.1, hy.2, hN.2.1.1, hN.2.1.2, hN.2.2.1.1, hN.2.2.1.2]

end HarmonicMap
