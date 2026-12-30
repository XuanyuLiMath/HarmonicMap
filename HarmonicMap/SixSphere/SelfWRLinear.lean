module

public import HarmonicMap.Defs.SelfWRDensity
public import HarmonicMap.SixSphere.SelfWRIntegral
import HarmonicMap.SixSphere.SelfAngularPoles
import HarmonicMap.SixSphere.SelfG16Moment
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# The coefficient of the squared linear mode

III.4A.3, `main.tex` lines 13818–13825. Integrate the
potential and kinetic terms together as a polynomial in
radius and use the upper bound on its first moment.
-/

open MeasureTheory Set
open scoped RealInnerProductSpace

public section

namespace HarmonicMap

local notation "𝔼" => EuclideanSpace ℝ (Fin 7)
local notation "𝕊" => Metric.sphere (0 : 𝔼) 1
local notation "μ" => sphereMeasure 𝔼

/-- The linear contribution to (WR) including the two constant charges. -/
theorem self_wr_linear (a : 𝔼) (ha : ‖a‖ = 1) :
    let ν := (μ).map (fun ξ : 𝕊 => (⟪(ξ : 𝔼), a⟫ : ℝ))
    3.07 < (∫ t, selfWRLinear t ∂ν) + (2 * selfWRSeven / 7 - 1.75) := by
  intro ν
  let r := fun t : ℝ => Real.sqrt (1 - t ^ 2)
  let c : ℕ → ℝ
    | 0 => -47.29
    | 1 => -2 * selfWRU 1
    | 2 => selfWRSigma + 4.84
    | 3 => 2 * (selfWRU 1 + 1.625)
    | 4 => selfWRBc + 42.45
    | 5 => -3.25
    | _ => 1.14
  have h : selfWRLinear =ᵐ[ν] fun t => ∑ j ∈ Finset.range 7, c j * r t ^ j := by
    filter_upwards [(self_angular_poles a ha).1] with t ht
    have he : t ^ 2 = 1 - r t ^ 2 := by
      rw [show r t ^ 2 = _ from Real.sq_sqrt ht.le, sub_sub_cancel]
    change selfWRBc * (1 - t ^ 2) ^ 2 + 1.14 * (1 - t ^ 2) ^ 3 +
      selfWRSigma * (1 - t ^ 2) + (-89.74 + 42.45 * t ^ 2) * t ^ 2 -
      2 * r t * t ^ 2 * selfWRU (t ^ 2) = _
    rw [he]
    norm_num [Finset.sum_range_succ, c, selfWRU]
    ring
  rw [integral_congr_ae h, (self_wr_polynomial_integral a ha 7 c).1]
  norm_num [Finset.sum_range_succ, selfWRMoment, c, selfWRU, selfWRSigma, selfWRBc, selfWRSeven]
  linarith only [self_radial_reference_bounds.2]

end HarmonicMap
