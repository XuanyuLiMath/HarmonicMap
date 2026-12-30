module

public import HarmonicMap.SixSphere.SelfMRSource

/-!
# The three signed source integrals

III.6B.4 of `main.tex`. Integrate the exact source response before using
any inverse-square bound.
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
local notation "𝓢" => (𝓛 × 𝓛 × 𝓑)
local notation "𝕄" => Matrix (Fin 6) (Fin 6) ℝ

local notation "𝓦" => (ℝ × 𝕄 × 𝕄)

private theorem mr_product (a : 𝔼) (ha : ‖a‖ = 1)
    {F S : ℝ → 𝕄} (hf : Continuous F) (hs : ContinuousOn S (Icc (-1) 1)) :
    let ν := (μ).map (fun ξ : 𝕊 => (⟪(ξ : 𝔼), a⟫ : ℝ))
    Integrable (fun t => (F t * (S t)ᵀ).trace) ν := by
  intro ν
  simp_rw [self_ak_pair]
  exact self_pair_integrable a ha (continuousOn_finsetSum _ fun i _ =>
    continuousOn_finsetSum _ fun j _ =>
      (self_le_mat_entry hf.continuousOn i j).mul (self_le_mat_entry hs i j))

/-- The sum of the three linear terms used by the scalar and matrix completions. -/
theorem self_mr_integral (a : 𝔼) (ha : ‖a‖ = 1) (F : ℝ → 𝓦 → ℝ)
    (hf : ∀ x, Continuous (fun t => F t x))
    (hl : ∀ t, ∀ x y : 𝓦, ∀ q : ℝ, F t (x + q • y) = F t x + q * F t y)
    {h : ℝ → ℝ} {S N : ℝ → 𝕄} (hh : ContinuousOn h (Icc (-1) 1))
    (hs : ContinuousOn S (Icc (-1) 1)) (hn : ContinuousOn N (Icc (-1) 1))
    (he : ∀ t, (S t)ᵀ = S t ∧ (S t).trace = 0 ∧ (N t)ᵀ = -N t) :
    let ν := (μ).map (fun ξ : 𝕊 => (⟪(ξ : 𝔼), a⟫ : ℝ))
    selfMPLinear ν (selfMRTrace F) (selfMRSym F) (selfMRSkew F) h S N =
      ∫ t, F t (h t, S t, N t) ∂ν := by
  intro ν
  obtain ⟨cf, cg, cj⟩ := self_mr_continuous hf
  have i₁ : Integrable (fun t => selfMRTrace F t * h t) ν :=
    self_pair_integrable a ha (cf.continuousOn.mul hh)
  have i₂ := mr_product a ha cg hs
  have i₃ := mr_product a ha cj hn
  have i₄ : Integrable (fun t => selfMRTrace F t * h t + (selfMRSym F t * (S t)ᵀ).trace) ν :=
    i₁.add i₂
  rw [selfMPLinear, ← integral_add i₁ i₂, ← integral_add i₄ i₃]
  exact integral_congr_ae (ae_of_all _ fun t =>
    (self_mr_eval F t (hl t) (h t) (S t) (N t) (he t).1 (he t).2.1 (he t).2.2).symm)

end HarmonicMap
