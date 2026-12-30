module

public import HarmonicMap.SixSphere.SelfWDFeeIntegral
public import HarmonicMap.SixSphere.SelfWJIntegrable
import HarmonicMap.SixSphere.SelfAngularPoles
import HarmonicMap.SixSphere.SelfPairIntegral
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.Ring

/-!
# Integrability of the remaining weak terms

III.4E.3 and III.4E.4 of `main.tex`. The reciprocal squared
radius in (4E.1) is integrable for the height law. The two
piecewise costs on degree one are bounded and measurable.
-/

open MeasureTheory Metric Set
open scoped RealInnerProductSpace

public section

namespace HarmonicMap

local notation "𝔼" => EuclideanSpace ℝ (Fin 7)
local notation "𝕊" => sphere (0 : 𝔼) 1
local notation "μ" => sphereMeasure 𝔼

private theorem wd_gradient_integrable (a : 𝔼) (ha : ‖a‖ = 1)
    {F : ℝ → ℝ} (hf : ContinuousOn F (Icc (-1) 1)) (b c : ℝ) :
    let ν := (μ).map (fun ξ : 𝕊 => (⟪(ξ : 𝔼), a⟫ : ℝ))
    Integrable (fun t => (b / Real.sqrt (1 - t ^ 2) ^ 2 - c) * F t) ν := by
  intro ν
  have hc : Continuous (fun _ : ℝ => -c) := continuous_const
  refine (self_wj_integrable a ha hc hf b).congr ?_
  filter_upwards [(self_angular_poles a ha).1] with t ht
  rw [Real.sq_sqrt ht.le]
  ring

/-- Integrability of the combined terms from the first three weak angular degrees. -/
theorem self_wd_weighted_integral (a : 𝔼) (ha : ‖a‖ = 1) {τ : ℝ} (hs : 0 ≤ τ)
    {E O : ℕ → ℝ → ℝ} (he : ∀ n, ContinuousOn (E n) (Icc (-1) 1))
    (ho : ∀ n, ContinuousOn (O n) (Icc (-1) 1)) :
    let ν := (μ).map (fun ξ : 𝕊 => (⟪(ξ : 𝔼), a⟫ : ℝ))
    let r := fun z : ℝ => Real.sqrt (1 - z ^ 2)
    let M := fun z => E 2 z + O 2 z
    Integrable (fun z => selfWDHO (z ^ 2) τ * E 1 z + selfWDHE (z ^ 2) * O 1 z +
      (22.49 + 53.31 * (1 - z ^ 2) + 9.34 / (1 - z ^ 2) - 14 * r z) * M z + 36 * O 2 z +
      τ * ((12 / r z ^ 2 - 11.26) * E 2 z + (8 / r z ^ 2 - 2) * O 2 z) +
      (16.85 + 36 * τ) * E 3 z + (16.85 + 14 * τ) * O 3 z) ν := by
  intro ν r M
  obtain ⟨h₁, h₂⟩ := self_wd_fee_integral a ha hs (he 1) (ho 1)
  let A := fun z => 22.49 + 53.31 * (1 - z ^ 2) - 14 * r z
  have hA : Continuous A := by unfold A r; fun_prop
  have hm : ContinuousOn M (Icc (-1) 1) := (he 2).add (ho 2)
  have h₃ : Integrable (fun z =>
      (22.49 + 53.31 * (1 - z ^ 2) + 9.34 / (1 - z ^ 2) - 14 * r z) * M z) ν := by
    refine (self_wj_integrable a ha hA hm 9.34).congr (ae_of_all _ fun z => ?_)
    unfold A
    ring
  have h₄ := wd_gradient_integrable a ha (he 2) 12 11.26
  have h₅ := wd_gradient_integrable a ha (ho 2) 8 2
  have h₆ := self_pair_integrable a ha (ho 2)
  have h₇ := self_pair_integrable a ha (he 3)
  have h₈ := self_pair_integrable a ha (ho 3)
  have h := ((h₁.add h₂).add h₃).add (h₆.const_mul 36)
  exact ((h.add ((h₄.add h₅).const_mul τ)).add
    (h₇.const_mul (16.85 + 36 * τ))).add (h₈.const_mul (16.85 + 14 * τ))

end HarmonicMap
