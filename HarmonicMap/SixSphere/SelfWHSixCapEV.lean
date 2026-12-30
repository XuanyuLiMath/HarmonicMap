module

public import HarmonicMap.SixSphere.SelfWHSixEV
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Low and remaining masses of the EV coefficient

III.4F.2 of `main.tex`. For the entries in (WH6) use the squared norm minus
the squared projections. Bound the subtracted squares by affine
lower estimates near the exact moment values.
-/

open MeasureTheory Metric
open scoped RealInnerProductSpace

public section

namespace HarmonicMap

local notation "𝔼" => EuclideanSpace ℝ (Fin 7)
local notation "𝔽" => EuclideanSpace ℝ (Fin 6)
local notation "𝕊" => sphere (0 : 𝔼) 1
local notation "𝕋" => sphere (0 : 𝔽) 1
local notation "μ" => sphereMeasure 𝔼
local notation "σ" => sphereMeasure 𝔽
local notation "𝓛" => Lp ℝ 2 μ
local notation "𝓗" => Lp ℝ 2 σ

/-- Projection estimates for EV with the norms of the test profiles included. -/
theorem self_wh_six_cap_ev (a : 𝔼) (ha : ‖a‖ = 1) :
    let ν := (μ).map (fun ξ : 𝕊 => (⟪(ξ : 𝔼), a⟫ : ℝ))
    let r := fun t : ℝ => Real.sqrt (1 - t ^ 2)
    let f := fun t => t * selfWHSixEV (r t)
    let p := ∫ t, r t * t * f t ∂ν
    21 / 2 * p ^ 2 ≤ 56.5 ^ 2 ∧
    (∫ t, f t ^ 2 ∂ν) - 21 / 2 * p ^ 2 ≤ 11.5 ^ 2 := by
  intro ν r f p
  obtain ⟨hF, hp⟩ := self_wh_six_ev a ha
  have h₁ : (∫ t, f t ^ 2 ∂ν) = ∫ t, t ^ 2 * selfWHSixEV (r t) ^ 2 ∂ν :=
    integral_congr_ae (ae_of_all _ fun t => mul_pow _ _ _)
  have h₂ : p = ∫ t, t ^ 2 * r t * selfWHSixEV (r t) ∂ν := by
    refine integral_congr_ae (ae_of_all _ fun t => ?_)
    dsimp only [f]
    ring
  have h := h₁.trans hF
  have h' := h₂.trans hp
  have hl := Real.pi_gt_d20
  have hu := Real.pi_lt_d20
  have hv : p ^ 2 ≤ (17342 / 1000 : ℝ) ^ 2 :=
    sq_le_sq' (by linarith only [hl, hu, h']) (by linarith only [hl, hu, h'])
  constructor
  · linarith only [hv]
  linarith only [h, h', hl, hu, sq_nonneg (p - (17341 : ℝ) / 1000)]

end HarmonicMap
