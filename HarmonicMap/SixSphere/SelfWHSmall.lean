module

public import HarmonicMap.SixSphere.SelfWHRaising
import HarmonicMap.SixSphere.SelfWHAdjacent
import HarmonicMap.SixSphere.SelfXOPrices
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity

/-!
# The two adjacent interactions at weak degree two

III.4E.2 and III.4E.4, `main.tex` lines 15325–15333 and 15487–15495.
The squared angular factor from one to two is 5/24. Completing the
square at degree one adds its cost to the coefficient from (WH2).
-/

open MeasureTheory
open scoped RealInnerProductSpace

public section

namespace HarmonicMap

local notation "𝔽" => EuclideanSpace ℝ (Fin (5 + 1))
local notation "𝓛" => Lp ℝ 2 (sphereMeasure 𝔽)

/-- The two contributions to the degree-two coefficient in (4E.1). -/
theorem self_wh_small (J : 𝔽) {u v w : 𝓛}
    (hu : u ∈ sphericalHarmonic 5 1) (hv : v ∈ sphericalHarmonic 5 2)
    (hw : w ∈ sphericalHarmonic 5 3) {h c σ : ℝ} (hh : 0 < h) (hc : 0 ≤ c) (hs : 0 ≤ σ) :
    |⟪sphereMul 5 J u, v⟫| + |⟪sphereMul 5 J v, w⟫| ≤
      h * ‖u‖ ^ 2 + (0.05625 * ‖J‖ ^ 2 / (12.35 + c * σ) + 5 * ‖J‖ ^ 2 / (96 * h)) *
        ‖v‖ ^ 2 + (12.35 + c * σ) * ‖w‖ ^ 2 := by
  have h₁ : selfChainWeight 1 0 = Real.sqrt (5 / 24) :=
    congrArg Real.sqrt (by norm_num)
  have hk : (selfChainWeight 1 0 * ‖J‖) ^ 2 ≤ 4 * h * (5 * ‖J‖ ^ 2 / (96 * h) * 1) := by
    rw [mul_one, h₁, mul_pow, Real.sq_sqrt (by norm_num), ← mul_div_assoc,
      le_div_iff₀ (by positivity)]
    linarith only
  have h₁₂ := (self_wh_raising 1 J hu hv).trans (self_xo_complete hh hk ‖u‖ ‖v‖)
  have h₂₃ := self_wh_raising 2 J hv hw
  rw [self_wh_weights.1] at h₂₃
  linarith only [h₁₂, h₂₃.trans (self_wh_adjacent_two hs hc ‖J‖ ‖v‖ ‖w‖)]

end HarmonicMap
