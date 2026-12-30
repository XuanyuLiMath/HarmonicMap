module

public import HarmonicMap.Defs.SelfLC
public import HarmonicMap.SixSphere.SelfWRSixEval
import Mathlib.Tactic.Ring

/-!
# Moments of the two shifts in the even quadratic

III.6B.3 of `main.tex`, (EV10). Evaluate the squared mean and the
derivative weight separately in the signed height measure.
-/

open MeasureTheory Metric
open scoped RealInnerProductSpace

public section

namespace HarmonicMap

local notation "𝔼" => EuclideanSpace ℝ (Fin 7)
local notation "𝔽" => EuclideanSpace ℝ (Fin 6)
local notation "𝕊" => sphere (0 : 𝔼) 1
local notation "μ" => sphereMeasure 𝔼

/-- The constant moments in (EV10), with the mean in the shifted coordinates. -/
theorem self_lc_moments (a : 𝔼) (ha : ‖a‖ = 1) (b v : 𝔽) :
    let ν := (μ).map (fun ξ : 𝕊 => (⟪(ξ : 𝔼), a⟫ : ℝ))
    (∫ t, ‖selfLCMean b v t‖ ^ 2 ∂ν) =
      0.2275 * ‖b‖ ^ 2 - 0.4 * ⟪b, v⟫ + ‖v‖ ^ 2 ∧
    (∫ t, t ^ 2 * (1 - 0.8 * t ^ 2) ^ 2 ∂ν) = 31 / 385 := by
  intro ν
  constructor
  · let c₀ := 0.575 ^ 2 * ‖b‖ ^ 2 - 1.15 * ⟪b, v⟫ + ‖v‖ ^ 2
    let c₁ := 5.25 * (⟪b, v⟫ - 0.575 * ‖b‖ ^ 2)
    let c₂ := 2.625 ^ 2 * ‖b‖ ^ 2
    refine Eq.trans ?_ ((self_wr_six_eval_4 a ha c₀ c₁ c₂ 0 0).trans ?_)
    · refine integral_congr_ae (ae_of_all _ fun t => ?_)
      dsimp only [selfLCMean, c₀, c₁, c₂]
      rw [norm_add_sq_real, real_inner_smul_left, norm_smul, mul_pow, Real.norm_eq_abs, sq_abs]
      ring
    · unfold c₀ c₁ c₂
      ring
  · refine Eq.trans ?_ ((self_wr_six_eval_4 a ha 0 1 (-1.6) 0.64 0).trans ?_)
    · exact integral_congr_ae (ae_of_all _ fun t => by ring)
    · ring

end HarmonicMap
