module

public import HarmonicMap.SixSphere.SelfWRSixEval
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Norms of the cubic and quartic projections

III.4D.2, `main.tex` lines 14941–14950. After the lower modes
are removed from the two products, their scalar factors are
monic polynomials of degrees three and four in the signed height.
-/

open MeasureTheory Metric
open scoped RealInnerProductSpace

public section

namespace HarmonicMap

local notation "𝔼" => EuclideanSpace ℝ (Fin 7)
local notation "𝕊" => sphere (0 : 𝔼) 1
local notation "μ" => sphereMeasure 𝔼

/-- Squared norms of the monic cubic and quartic under the signed height law. -/
theorem self_xo_projection_norm (a : 𝔼) (ha : ‖a‖ = 1) :
    let ν := (μ).map (fun ξ : 𝕊 => (⟪(ξ : 𝔼), a⟫ : ℝ))
    let L := fun t : ℝ => t ^ 3 - t / 3
    let M := fun t : ℝ => t ^ 4 - 6 / 11 * t ^ 2 + 1 / 33
    (∫ t, L t ^ 2 ∂ν) = 4 / 693 ∧ (∫ t, M t ^ 2 ∂ν) = 128 / 99099 := by
  intro ν L M
  constructor
  · refine Eq.trans ?_ ((self_wr_six_eval_4 a ha 0 (1 / 9) (-2 / 3) 1 0).trans (by norm_num))
    refine integral_congr_ae (ae_of_all _ fun t => ?_)
    dsimp only [L]
    ring
  · refine Eq.trans ?_ ((self_wr_six_eval_4 a ha (1 / 1089) (-4 / 121)
      (36 / 121 + 2 / 33) (-12 / 11) 1).trans (by norm_num))
    refine integral_congr_ae (ae_of_all _ fun t => ?_)
    dsimp only [M]
    ring

/-- The two rounded projection bounds, squared to keep the arithmetic rational. -/
theorem self_xo_projection_constants :
    (21 / 8 : ℝ) ^ 2 * (4 / 693) ≤ 0.20 ^ 2 ∧
      (21 / 8 * 0.3975 : ℝ) ^ 2 * (128 / 99099) ≤ (0.369 * 0.102) ^ 2 := by
  norm_num

end HarmonicMap
