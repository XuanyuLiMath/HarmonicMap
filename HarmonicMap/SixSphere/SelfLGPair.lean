module

public import HarmonicMap.SixSphere.SelfLEPrice
import Mathlib.Tactic.Ring

/-!
# Grouping the two column prices by matrix component

III.6B.1 of `main.tex`. Collect the trace, symmetric and skew terms
of (EV1) separately for the three applications of (EV2).
-/

open MeasureTheory Metric Set
open scoped RealInnerProductSpace Matrix.Norms.Frobenius

public section

namespace HarmonicMap

local notation "𝔼" => EuclideanSpace ℝ (Fin 7)
local notation "𝕊" => sphere (0 : 𝔼) 1
local notation "μ" => sphereMeasure 𝔼
local notation "𝕄" => Matrix (Fin 6) (Fin 6) ℝ

/-- The integrated pair price as three weighted sums of squared column norms. -/
theorem self_lg_pair (a : 𝔼) (ha : ‖a‖ = 1) (w : ℝ)
    {h k : ℝ → ℝ} {S N T R : ℝ → 𝕄}
    (hh : ContinuousOn h (Icc (-1) 1)) (hk : ContinuousOn k (Icc (-1) 1))
    (hs : ContinuousOn S (Icc (-1) 1)) (hn : ContinuousOn N (Icc (-1) 1))
    (ht : ContinuousOn T (Icc (-1) 1)) (hr : ContinuousOn R (Icc (-1) 1)) :
    let ν := (μ).map (fun ξ : 𝕊 => (⟪(ξ : 𝔼), a⟫ : ℝ))
    let u := w / (w - 1)
    let v := 5 * u / (5 * u - 3)
    (∫ t, selfLEPair w (h t) (k t) (S t) (N t) (T t) (R t) ∂ν) =
      w * ((∫ t, h t ^ 2 ∂ν) / 20 + (∫ t, k t ^ 2 ∂ν) / 280) +
      u * ((∫ t, ‖S t‖ ^ 2 ∂ν) / 20 + (∫ t, ‖T t‖ ^ 2 ∂ν) / 280) +
      v * ((∫ t, ‖N t‖ ^ 2 ∂ν) / 20 + (∫ t, ‖R t‖ ^ 2 ∂ν) / 280) := by
  intro ν u v
  obtain ⟨i₁, h₁⟩ := self_le_price a ha w hh hs hn
  obtain ⟨i₂, h₂⟩ := self_le_price a ha w hk ht hr
  unfold selfLEPair v u ν
  rw [integral_add (i₁.div_const _) (i₂.div_const _), integral_div, integral_div, h₁, h₂]
  ring

end HarmonicMap
