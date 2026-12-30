module

public import HarmonicMap.SixSphere.SelfWRSixEval
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Polynomial residuals for the high mean

III.6B.1 of `main.tex`, (EV4). For squared height x the first two
moments of x² agree with those of −1/33 + 6x/11. Evaluate the square
of the difference and the unprojected cubic square.
-/

open MeasureTheory Metric
open scoped RealInnerProductSpace

public section

namespace HarmonicMap

local notation "𝔼" => EuclideanSpace ℝ (Fin 7)
local notation "𝕊" => sphere (0 : 𝔼) 1
local notation "μ" => sphereMeasure 𝔼

/-- The projected quadratic and full cubic bounds in (EV4). -/
theorem self_li_poly (a : 𝔼) (ha : ‖a‖ = 1) :
    let ν := (μ).map (fun ξ : 𝕊 => (⟪(ξ : 𝔼), a⟫ : ℝ))
    let P := fun t : ℝ => (t ^ 2) ^ 2 - ((-1 / 33) + 6 / 11 * t ^ 2)
    (∫ t, P t ^ 2 ∂ν) ≤ 0.036 ^ 2 ∧ (∫ t, ((t ^ 2) ^ 3) ^ 2 ∂ν) ≤ 0.11 ^ 2 := by
  intro ν P
  have hp : (∫ t, P t ^ 2 ∂ν) = 128 / 99099 := by
    refine Eq.trans ?_ ((self_wr_six_eval_4 a ha (1 / 1089) (-4 / 121)
      (36 / 121 + 2 / 33) (-12 / 11) 1).trans ?_)
    · refine integral_congr_ae (ae_of_all _ fun t => ?_)
      unfold P
      ring
    · norm_num
  have hc : (∫ t, ((t ^ 2) ^ 3) ^ 2 ∂ν) = 1 / 221 := by
    refine Eq.trans ?_ ((self_even_moments a ha 6).2.1.trans ?_)
    · exact integral_congr_ae (ae_of_all _ fun t => by ring)
    · norm_num
  rw [hp, hc]
  norm_num

end HarmonicMap
