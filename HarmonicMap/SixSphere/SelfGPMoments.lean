module

public import HarmonicMap.SixSphere.SelfWRWeight
import HarmonicMap.SixSphere.SelfG16Moment
import HarmonicMap.SixSphere.SelfGapRadius
import HarmonicMap.SixSphere.SelfOddFactors
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum.OfScientific
import Mathlib.Tactic.Ring

/-!
# Two moments of the linear terms in the odd remainder

III.4A.5, `main.tex` lines 13987–13996. The cubic profile already
occurs in (3B.1). The other squared multiplier is a degree-six
polynomial in the radius after removing the squared height.
-/

open MeasureTheory Finset
open scoped RealInnerProductSpace

public section

namespace HarmonicMap

local notation "𝔼" => EuclideanSpace ℝ (Fin 7)
local notation "𝕊" => Metric.sphere (0 : 𝔼) 1
local notation "μ" => sphereMeasure 𝔼

private theorem gp_weight_polynomial :
    ∃ c : ℕ → ℝ,
      (∀ r : ℝ, (r * selfWRU (1 - r ^ 2) - 22.5) ^ 2 = ∑ j ∈ range 7, c j * r ^ j) ∧
      ∀ M : ℝ, 0.92038 < M →
        (∑ j ∈ range 7, c j * (selfWRMoment M j / (7 + (j : ℝ)))) < 2.2 := by
  let c : ℕ → ℝ
    | 0 => 22.5 ^ 2
    | 1 => -45 * selfWRU 1
    | 2 => selfWRU 1 ^ 2
    | 3 => 45 * 1.625
    | 4 => -2 * 1.625 * selfWRU 1
    | 6 => 1.625 ^ 2
    | _ => 0
  refine ⟨c, ?_, ?_⟩
  · intro r
    norm_num [sum_range_succ, c, selfWRU]
    ring
  · intro M hM
    norm_num [sum_range_succ, c, selfWRMoment, selfWRU]
    linarith only [hM]

/-- Squared norms of the two corrections to the shifted weight in (GP2). -/
theorem self_gp_moments (a : 𝔼) (ha : ‖a‖ = 1) :
    let ν := (μ).map (fun ξ : 𝕊 => (⟪(ξ : 𝔼), a⟫ : ℝ))
    let r := fun t : ℝ => Real.sqrt (1 - t ^ 2)
    (∫ t, t ^ 2 * (t ^ 2 - 1 / 3) ^ 2 ∂ν) = 4 / 693 ∧
      (∫ t, t ^ 2 * (r t * selfWRU (t ^ 2) - 22.5) ^ 2 ∂ν) < 2.2 := by
  intro ν r
  constructor
  · simpa only [mul_pow] using (self_odd_profile_moments a ha).1
  · obtain ⟨c, hc, h⟩ := gp_weight_polynomial
    refine lt_of_eq_of_lt ?_ (h _ self_radial_reference_bounds.1)
    refine Eq.trans (integral_congr_ae ?_) (self_wr_polynomial_integral a ha 7 c).2
    filter_upwards [(self_gap_radius a ha).2.2] with t ht
    have hx : 1 - r t ^ 2 = t ^ 2 := by rw [show r t ^ 2 = 1 - t ^ 2 from ht, sub_sub_cancel]
    exact congrArg (t ^ 2 * ·) (by rw [← hc (r t), hx])

end HarmonicMap
