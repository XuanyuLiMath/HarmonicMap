module

public import HarmonicMap.SixSphere.SelfLMCompare
public import HarmonicMap.SixSphere.SelfLMColumns
public import HarmonicMap.SixSphere.SelfLMCost
public import HarmonicMap.SixSphere.SelfLMMoment
public import HarmonicMap.SixSphere.SelfLMIntegrable
public import HarmonicMap.SixSphere.SelfAngularPoles
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# The angular quadratic after paying for the high mean

III.6B.2 of `main.tex`. Combine the tangent inequalities with
the three radial estimates. The correction from (EV3) splits
into the same three moments that occur in the lower bounds.
-/

open MeasureTheory Metric Set Matrix
open scoped ContDiff RealInnerProductSpace Matrix.Norms.Frobenius

public section

namespace HarmonicMap

local notation "𝔼" => EuclideanSpace ℝ (Fin 7)
local notation "𝔽" => EuclideanSpace ℝ (Fin 6)
local notation "𝕊" => sphere (0 : 𝔼) 1
local notation "𝕋" => sphere (0 : 𝔽) 1
local notation "μ" => sphereMeasure 𝔼
local notation "σ" => sphereMeasure 𝔽
local notation "𝓛" => Lp ℝ 2 σ
local notation "𝓑" => (Fin 6 → 𝓛)
local notation "𝕄" => Matrix (Fin 6) (Fin 6) ℝ

private theorem lm_finish {A C E F G J Q τ : ℝ}
    (ha : A ≤ F + 14 * τ * Q) (hf : F ≤ E + G - τ * J) (hc : C = J - 14 * Q) :
    A ≤ E + G - τ * C := by
  rw [hc]
  linarith only [ha, hf]

/-- Estimate (EV5) for the full angular quadratic with the costs from (EV3) and (EC3). -/
theorem self_lm_five (a : 𝔼) (ha : ‖a‖ = 1) {B T : ℝ → 𝓑}
    (hb : ContinuousOn B (Icc (-1) 1)) (ht : ContinuousOn T (Icc (-1) 1))
    (hm : ∀ t k, B t k ∈ sphericalHarmonic 5 2)
    (hm' : ∀ t k, T t k ∈ sphericalHarmonic 5 2)
    (he : ∀ t ∈ Icc (-1) 1, B (-t) = B t)
    (hd : ∀ t ∈ Ioo (-1) 1, HasDerivAt B ((1 - t ^ 2)⁻¹ • T t) t)
    {p g δ c τ : ℝ} (hp : 0 ≤ p) (hg : 0 ≤ g) (hδ : 0 ≤ δ)
    (hτ : 0 ≤ τ) (hc : 0 ≤ 6.1136 - τ)
    (hy : 0 < selfLKW (selfLLLY p g τ) (6.1136 - τ))
    (hz : 0 < selfLKW (selfLLLA p g τ) (6.1136 - τ)) :
    let ν := (μ).map (fun ξ : 𝕊 => (⟪(ξ : 𝔼), a⟫ : ℝ))
    let r := fun t : ℝ => Real.sqrt (1 - t ^ 2)
    selfLMBound ν p g δ c τ B ≤
      (∫ t, selfECForm p (r t) g δ c (B t) (T t) ∂ν) +
        (∫ t, selfLCPure (B t) (T t) ∂ν) - τ * selfLHCost ν B T := by
  intro ν r
  have hk : 0 ≤ 0.52 * g + δ := by positivity
  obtain ⟨hi, h⟩ := self_lm_columns (c := c) a ha hb ht hm hm' he hd hk hτ hc hy hz
  obtain ⟨hj, hcost⟩ := self_lm_cost a ha hb ht
  rw [self_lm_moment a ha hb hm] at hcost
  refine lm_finish h ?_ hcost
  obtain ⟨hi₁, hi₂⟩ := self_lm_integrable a ha hb ht p g δ c
  have hab : Integrable (fun t => selfECForm p (r t) g δ c (B t) (T t) +
      selfLCPure (B t) (T t)) ν := hi₁.add hi₂
  unfold ν r at hab ⊢
  rw [← integral_add hi₁ hi₂, ← integral_const_mul, ← integral_sub hab (hj.const_mul _)]
  refine integral_mono_ae hi ((hi₁.add hi₂).sub (hj.const_mul _)) ?_
  filter_upwards [(self_angular_poles a ha).1] with t ht'
  exact self_lm_compare hp hg ht' (hm t) (hm' t)

end HarmonicMap
