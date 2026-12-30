module

public import HarmonicMap.SixSphere.SelfLMJoin
public import HarmonicMap.SixSphere.SelfLMColumn
public import HarmonicMap.SixSphere.SelfLMMaps
public import HarmonicMap.SixSphere.SelfLMSplit
import Mathlib.Tactic.Linarith

/-!
# The lower bound on the three angular columns

III.6B.2 of `main.tex`. Project the value and derivative by
the same continuous linear maps. The third slope is smaller
than the second, so its absorption coefficient is positive too.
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

/-- The estimate (EV5) with the moment of each angular component displayed. -/
theorem self_lm_columns (a : 𝔼) (ha : ‖a‖ = 1) {B T : ℝ → 𝓑}
    (hb : ContinuousOn B (Icc (-1) 1)) (ht : ContinuousOn T (Icc (-1) 1))
    (hm : ∀ t k, B t k ∈ sphericalHarmonic 5 2)
    (hm' : ∀ t k, T t k ∈ sphericalHarmonic 5 2)
    (he : ∀ t ∈ Icc (-1) 1, B (-t) = B t)
    (hd : ∀ t ∈ Ioo (-1) 1, HasDerivAt B ((1 - t ^ 2)⁻¹ • T t) t)
    {p g δ c τ : ℝ} (hk : 0 ≤ 0.52 * g + δ) (hτ : 0 ≤ τ) (hc : 0 ≤ 6.1136 - τ)
    (hy : 0 < selfLKW (selfLLLY p g τ) (6.1136 - τ))
    (hz : 0 < selfLKW (selfLLLA p g τ) (6.1136 - τ)) :
    let ν := (μ).map (fun ξ : 𝕊 => (⟪(ξ : 𝔼), a⟫ : ℝ))
    let F := fun t => selfLMForm p g δ c τ t (B t) (T t)
    Integrable F ν ∧ selfLMBound ν p g δ c τ B ≤ (∫ t, F t ∂ν) +
      14 * τ * (‖selfLHQ ν (fun t => selfLBUpper (B t))‖ ^ 2 +
        ‖selfLHQ ν (fun t => selfLBLower (B t))‖ ^ 2 +
        ∑ i, ‖selfLHQ ν (fun t => selfLMTangent (B t) i)‖ ^ 2) := by
  intro ν F
  obtain ⟨Y, A, N, hY, hA, hN⟩ := self_lm_maps
  have hn : 0 < selfLKW (selfLLLA p g τ - 12.67) (6.1136 - τ) := by
    unfold selfLKW at hz ⊢
    linarith only [hz]
  let d := (1.52 + c) * (g + δ)
  have h₁ := self_lm_column a ha hb ht he hd (P := selfLBLower) ⟨Y, hY⟩
    (fun t => (self_lm_split (hm t)).1) (fun t => (self_lm_split (hm' t)).1)
    (selfLLCY p g d τ) hk hτ hc hy
  have h₂ := self_lm_column a ha hb ht he hd (P := selfLBUpper) ⟨A, hA⟩
    (fun t => (self_lm_split (hm t)).2.1) (fun t => (self_lm_split (hm' t)).2.1)
    (selfLLCA p g d τ) hk hτ hc hz
  have h₃ (i : Fin 6) :=
    self_lm_column a ha hb ht he hd (P := fun y => selfLMTangent y i) ⟨N i, hN i⟩
      (fun t => (self_lm_split (hm t)).2.2.1 i) (fun t => (self_lm_split (hm' t)).2.2.1 i)
      (selfLLCA p g d τ + 18.79) hk hτ hc hn
  exact self_lm_join h₁ h₂ h₃

end HarmonicMap
