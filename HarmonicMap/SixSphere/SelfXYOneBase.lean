module

public import HarmonicMap.SixSphere.SelfWRIntegral
import HarmonicMap.SixSphere.SelfAngularPoles
import HarmonicMap.SixSphere.SelfG16Moment
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# The radial coefficient of the weak interaction

III.4C.1, `main.tex` lines 14575 and 14659–14660. Write the square
of L₀ as a polynomial in the radius. The angular coordinate has
second moment one sixth.
-/

open MeasureTheory
open scoped RealInnerProductSpace

public section

namespace HarmonicMap

local notation "𝔼" => EuclideanSpace ℝ (Fin 7)
local notation "𝕊" => Metric.sphere (0 : 𝔼) 1
local notation "μ" => sphereMeasure 𝔼

/-- Squared norm estimate for the base term L₀ωⱼ of (XY1) per unit direction. -/
theorem self_xy_one_base (a : 𝔼) (ha : ‖a‖ = 1) :
    let ν := (μ).map (fun ξ : 𝕊 => (⟪(ξ : 𝔼), a⟫ : ℝ))
    let L := fun t : ℝ =>
      6.25 * Real.sqrt (1 - t ^ 2) * (1 + 0.1 * t ^ 2) - 9.2 - 5.7 * t ^ 2 - 2.7 * (t ^ 2) ^ 2
    (∫ t, L t ^ 2 ∂ν) / 6 ≤ 1.91 ^ 2 := by
  intro ν L
  let r := fun t : ℝ => Real.sqrt (1 - t ^ 2)
  let c : ℕ → ℝ
    | 0 => 309.76
    | 1 => -242
    | 2 => -343.454375
    | 3 => 174.625
    | 4 => 209.65625
    | 5 => -51
    | 6 => -59.549375
    | 7 => 3.375
    | _ => 7.29
  have h : (fun t => L t ^ 2) =ᵐ[ν] fun t => ∑ j ∈ Finset.range 9, c j * r t ^ j := by
    filter_upwards [(self_angular_poles a ha).1] with t ht
    have hx : t ^ 2 = 1 - r t ^ 2 := by
      rw [show r t ^ 2 = _ from Real.sq_sqrt ht.le, sub_sub_cancel]
    change (6.25 * r t * (1 + 0.1 * t ^ 2) - 9.2 - 5.7 * t ^ 2 - 2.7 * (t ^ 2) ^ 2) ^ 2 = _
    rw [hx]
    norm_num [Finset.sum_range_succ, c]
    ring
  rw [integral_congr_ae h, (self_wr_polynomial_integral a ha 9 c).1]
  norm_num [Finset.sum_range_succ, c, selfWRMoment]
  linarith only [self_radial_reference_bounds.1]

end HarmonicMap
