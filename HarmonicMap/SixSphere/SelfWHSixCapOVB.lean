module

public import HarmonicMap.SixSphere.SelfWHSixOVB
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Low and remaining masses of the OVB coefficient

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

/-- Projection estimates for OVB with the norms of the test profiles included. -/
theorem self_wh_six_cap_ovb (a : 𝔼) (ha : ‖a‖ = 1) :
    let ν := (μ).map (fun ξ : 𝕊 => (⟪(ξ : 𝔼), a⟫ : ℝ))
    let r := fun t : ℝ => Real.sqrt (1 - t ^ 2)
    let f := fun t => selfWHSixOVB (r t)
    let p := ∫ t, r t * f t ∂ν
    let q := ∫ t, r t * (t ^ 2 - 1 / 9) * f t ∂ν
    2079 / 32 * q ^ 2 ≤ 142 ^ 2 ∧
    (∫ t, f t ^ 2 ∂ν) - 7 / 6 * p ^ 2 - 2079 / 32 * q ^ 2 ≤ 33 ^ 2 := by
  intro ν r f p q
  obtain ⟨hF, hp, hq⟩ := self_wh_six_ovb a ha
  have h₂ : q = ∫ t, (t ^ 2 - 1 / 9) * r t * f t ∂ν := by
    refine integral_congr_ae (ae_of_all _ fun t => ?_)
    dsimp only
    rw [mul_comm (r t)]
  have h := h₂.trans hq
  have hl := Real.pi_gt_d20
  have hu := Real.pi_lt_d20
  have hv : q ^ 2 ≤ (17437 / 1000 : ℝ) ^ 2 :=
    sq_le_sq' (by linarith only [hl, hu, h]) (by linarith only [hl, hu, h])
  constructor
  · linarith only [hv]
  have hf : (∫ t, f t ^ 2 ∂ν) = _ := hF
  have hp' : p = _ := hp
  linarith only [hf, hp', h, hl, hu, sq_nonneg (p - (-80953 : ℝ) / 1000),
    sq_nonneg (q - (17436 : ℝ) / 1000)]

end HarmonicMap
