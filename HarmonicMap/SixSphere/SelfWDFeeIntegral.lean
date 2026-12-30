module

public import HarmonicMap.SixSphere.SelfWDFeeBounds
public import HarmonicMap.SixSphere.SelfPairIntegral

/-!
# Integrability of the degree-one costs

III.4E.4, (WH12) of `main.tex` lines 15456–15474. The costs are
bounded measurable multipliers of the continuous angular masses.
-/

open MeasureTheory Set
open scoped RealInnerProductSpace

public section

namespace HarmonicMap

local notation "𝔼" => EuclideanSpace ℝ (Fin 7)
local notation "𝕊" => Metric.sphere (0 : 𝔼) 1
local notation "μ" => sphereMeasure 𝔼

/-- Each degree-one mass is integrable with the cost of its opposite-parity neighbor. -/
theorem self_wd_fee_integral (a : 𝔼) (ha : ‖a‖ = 1) {τ : ℝ} (hs : 0 ≤ τ)
    {E O : ℝ → ℝ} (he : ContinuousOn E (Icc (-1) 1)) (ho : ContinuousOn O (Icc (-1) 1)) :
    let ν := (μ).map (fun ξ : 𝕊 => (⟪(ξ : 𝔼), a⟫ : ℝ))
    Integrable (fun z => selfWDHO (z ^ 2) τ * E z) ν ∧
      Integrable (fun z => selfWDHE (z ^ 2) * O z) ν := by
  intro ν
  obtain ⟨mO, mE⟩ := self_wd_fee_measurable τ
  constructor
  · refine (self_pair_integrable a ha he).bdd_mul (c := 5 + 1.15 * τ)
      mO.aestronglyMeasurable (ae_of_all _ fun z => ?_)
    obtain ⟨hp, hb, _⟩ := self_wd_fee_bounds hs (z ^ 2)
    rwa [Real.norm_eq_abs, abs_of_pos hp]
  · refine (self_pair_integrable a ha ho).bdd_mul (c := 12)
      mE.aestronglyMeasurable (ae_of_all _ fun z => ?_)
    obtain ⟨_, _, hp, hb⟩ := self_wd_fee_bounds hs (z ^ 2)
    rwa [Real.norm_eq_abs, abs_of_pos hp]

end HarmonicMap
