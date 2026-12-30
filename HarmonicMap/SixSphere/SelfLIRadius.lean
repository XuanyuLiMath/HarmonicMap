module

public import HarmonicMap.SixSphere.SelfWRSixEval
import HarmonicMap.SixSphere.SelfWRFiveIntegral
import HarmonicMap.SixSphere.SelfAngularPoles
import HarmonicMap.SixSphere.SelfPairIntegral
import HarmonicMap.SixSphere.SelfG16Moment
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Radius residual in the high-mean estimate

III.6B.1 of `main.tex`, (EV4). Separate the square into an ordinary
polynomial and one radius pairing, then apply the moments in III.6C.2.
-/

open MeasureTheory Metric
open scoped RealInnerProductSpace

public section

namespace HarmonicMap

local notation "𝔼" => EuclideanSpace ℝ (Fin 7)
local notation "𝕊" => sphere (0 : 𝔼) 1
local notation "μ" => sphereMeasure 𝔼

/-- An affine approximation in the squared height with radial L² error at most 0.020. -/
theorem self_li_radius (a : 𝔼) (ha : ‖a‖ = 1) :
    let ν := (μ).map (fun ξ : 𝕊 => (⟪(ξ : 𝔼), a⟫ : ℝ))
    let P := fun t : ℝ => Real.sqrt (1 - t ^ 2) * (1 + 0.1 * t ^ 2) - (1.009 - 0.54 * t ^ 2)
    (∫ t, P t ^ 2 ∂ν) ≤ 0.020 ^ 2 := by
  intro ν P
  let A := fun t : ℝ => 2.018081 * (t ^ 2) ^ 0 + (-1.88972) * (t ^ 2) ^ 1 +
    0.1016 * (t ^ 2) ^ 2 + (-0.01) * (t ^ 2) ^ 3 + 0 * (t ^ 2) ^ 4
  let C := fun t : ℝ => Real.sqrt (1 - t ^ 2) * (1 + 0.1 * t ^ 2 + 0 * (t ^ 2) ^ 2) *
    (1.009 + (-0.54) * t ^ 2)
  have iA : Integrable A ν := self_pair_integrable a ha (by unfold A; fun_prop)
  have iC : Integrable C ν := self_pair_integrable a ha (by unfold C; fun_prop)
  have he : (∫ t, P t ^ 2 ∂ν) = ∫ t, A t - 2 * C t ∂ν := by
    apply integral_congr_ae
    filter_upwards [(self_angular_poles a ha).1] with t ht
    unfold P A C
    rw [sub_sq, mul_pow, Real.sq_sqrt ht.le]
    ring
  rw [he, integral_sub iA (iC.const_mul 2), integral_const_mul]
  unfold A C
  rw [self_wr_six_eval_4 a ha 2.018081 (-1.88972) 0.1016 (-0.01) 0,
    self_wr_five_integral a ha 1 0.1 0 1.009 (-0.54)]
  linarith only [self_radial_reference_bounds.1]

end HarmonicMap
