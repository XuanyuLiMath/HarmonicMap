module

public import HarmonicMap.SixSphere.SelfWRPolynomial
public import HarmonicMap.SixSphere.SelfWRIntegral
import HarmonicMap.SixSphere.SelfG16Moment
import Mathlib.Tactic.Linarith

/-!
# Squared norm of the mixed weight

III.4A.3, `main.tex` lines 13826–13837. The exact
polynomial expansion gives a stronger bound than the one
required for the subsequent estimates.
-/

open MeasureTheory Set
open scoped RealInnerProductSpace

public section

namespace HarmonicMap

local notation "𝔼" => EuclideanSpace ℝ (Fin 7)
local notation "𝕊" => Metric.sphere (0 : 𝔼) 1
local notation "μ" => sphereMeasure 𝔼

/-- The squared norm of the shifted mixed coefficient in (WR). -/
theorem self_wr_weight (a : 𝔼) (ha : ‖a‖ = 1) :
    let ν := (μ).map (fun ξ : 𝕊 => (⟪(ξ : 𝔼), a⟫ : ℝ))
    let r := fun t : ℝ => Real.sqrt (1 - t ^ 2)
    (∫ t, t ^ 2 * (selfWRW (r t) + 54) ^ 2 ∂ν) < 0.293 := by
  intro ν r
  obtain ⟨c, hc, h⟩ := self_wr_polynomial
  obtain ⟨hp, hp'⟩ := h _ self_radial_reference_bounds.1
  refine lt_of_eq_of_lt ?_ (hp.trans_lt hp')
  simp_rw [hc]
  exact (self_wr_polynomial_integral a ha 9 c).2

end HarmonicMap
