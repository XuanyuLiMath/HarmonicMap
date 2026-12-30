module

public import HarmonicMap.SixSphere.SelfLCMoments
import HarmonicMap.SixSphere.SelfAngularMoments
import Mathlib.Tactic.Ring

/-!
# Squared norm of the even mean projection

III.6A.1 and III.6B.4 of `main.tex`. Express the cost of the projection
in (6B.6) in terms of the original mean and the quadratic moment.
-/

open MeasureTheory Metric
open scoped RealInnerProductSpace

public section

namespace HarmonicMap

local notation "𝔼" => EuclideanSpace ℝ (Fin 7)
local notation "𝔽" => EuclideanSpace ℝ (Fin 6)
local notation "𝕊" => sphere (0 : 𝔼) 1
local notation "μ" => sphereMeasure 𝔼

/-- The centered quadratic adds three sixteenths of the squared moment norm. -/
theorem self_mf_norm (a : 𝔼) (ha : ‖a‖ = 1) (m b : 𝔽) :
    let ν := (μ).map (fun ξ : 𝕊 => (⟪(ξ : 𝔼), a⟫ : ℝ))
    (∫ t : ℝ, ‖m + (21 / 8 * (t ^ 2 - 1 / 7)) • b‖ ^ 2 ∂ν) = ‖m‖ ^ 2 + 3 / 16 * ‖b‖ ^ 2 := by
  intro ν
  let v := m + (0.2 : ℝ) • b
  refine Eq.trans ?_ ((self_lc_moments a ha b v).1.trans ?_)
  · refine integral_congr_ae (ae_of_all _ fun t => ?_)
    exact congrArg (fun y : 𝔽 => ‖y‖ ^ 2) (self_angular_moment_projection (t ^ 2) b m)
  · unfold v
    rw [norm_add_sq_real, inner_add_right, real_inner_smul_right, real_inner_smul_right,
      real_inner_self_eq_norm_sq, real_inner_comm b m, norm_smul, mul_pow, Real.norm_eq_abs, sq_abs]
    ring

end HarmonicMap
