module

public import HarmonicMap.SixSphere.SelfWRSixEval
import Mathlib.Tactic.Ring

/-!
# Cost of the two translated squares in (SC3)

III.5C.3 of `main.tex`. The quadratic projection and the odd test
give a polynomial of degree three in squared height.
-/

open MeasureTheory Metric
open scoped RealInnerProductSpace

public section

namespace HarmonicMap

local notation "𝔼" => EuclideanSpace ℝ (Fin 7)
local notation "𝔽" => EuclideanSpace ℝ (Fin 6)
local notation "𝕊" => sphere (0 : 𝔼) 1
local notation "μ" => sphereMeasure 𝔼

/-- The constant cost from the quadratic projection and the weighted derivative test. -/
theorem self_sc_cost (a : 𝔼) (ha : ‖a‖ = 1) (b m : 𝔽) :
    let ν := (μ).map (fun ξ : 𝕊 => (⟪(ξ : 𝔼), a⟫ : ℝ))
    let v := m + (0.2 : ℝ) • b
    let P := fun t : ℝ => m + (21 / 8 * (t ^ 2 - 1 / 7)) • b
    let w := fun t : ℝ => t * (1 - 0.8 * t ^ 2)
    (∫ t, 5.2 * ‖P t‖ ^ 2 + (45 ^ 2 * 5 / 792) * w t ^ 2 * ‖b‖ ^ 2 ∂ν) =
      5.2 * (0.2275 * ‖b‖ ^ 2 - 0.4 * ⟪b, v⟫ + ‖v‖ ^ 2) +
        (45 ^ 2 * 5 / 792) * (1 / 7 - 1.6 / 21 + 0.64 * 5 / 231) * ‖b‖ ^ 2 := by
  intro ν v P w
  let K : ℝ := 45 ^ 2 * 5 / 792
  let c₀ := 5.2 * (‖m‖ ^ 2 - 0.75 * ⟪m, b⟫ + 0.375 ^ 2 * ‖b‖ ^ 2)
  let c₁ := 5.2 * (5.25 * ⟪m, b⟫ - 0.75 * 2.625 * ‖b‖ ^ 2) + K * ‖b‖ ^ 2
  let c₂ := (5.2 * 2.625 ^ 2 - 1.6 * K) * ‖b‖ ^ 2
  let c₃ := 0.64 * K * ‖b‖ ^ 2
  refine Eq.trans ?_ ((self_wr_six_eval_4 a ha c₀ c₁ c₂ c₃ 0).trans ?_)
  · refine integral_congr_ae (ae_of_all _ fun t => ?_)
    dsimp only [P, w, c₀, c₁, c₂, c₃, K]
    rw [norm_add_sq_real, norm_smul, mul_pow, Real.norm_eq_abs, sq_abs, real_inner_smul_right]
    ring
  · unfold v c₀ c₁ c₂ c₃ K
    rw [norm_add_sq_real, inner_add_right, real_inner_smul_right, real_inner_self_eq_norm_sq,
      real_inner_smul_right, norm_smul, mul_pow, Real.norm_eq_abs, sq_abs, real_inner_comm b m]
    ring

end HarmonicMap
