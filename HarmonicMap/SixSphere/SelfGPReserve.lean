module

public import HarmonicMap.SixSphere.SelfGPFloor
public import HarmonicMap.SixSphere.SelfGPCross
public import HarmonicMap.SixSphere.SelfGPMixed
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# The reserved odd mass and the trace charge

III.4A.5, `main.tex` lines 13986–14040. Use a single choice of
the parameter in the weak radial estimate. Keep the coefficient of
the trace remainder separate from the terms at degree four.
-/

open MeasureTheory Set
open scoped RealInnerProductSpace

public section

namespace HarmonicMap

local notation "𝔼" => EuclideanSpace ℝ (Fin 7)
local notation "𝕊" => Metric.sphere (0 : 𝔼) 1
local notation "μ" => sphereMeasure 𝔼

private theorem gp_retain {E l p S t σ G H Z A B : ℝ} (hG : 0 ≤ G)
    (he : E ≤ 2.625 + 10 / (1 + 5.5 * S) - 26.25 * l + 6 * (t - σ))
    (ha : -4 * G - 0.177 * l ≤ A)
    (hb : -B ≤ (37 - 10 * p) * l * H +
      ((1.9 * E + 26.25 * l) * G - (1.4 * E + 26.25 * l) * Z)) :
    let τ := E / 20
    (15 + 15.375 - 10 / (1 + 5.5 * S)) * G - (37 - 10 * p) * l * H - 0.177 * l ≤
      ((37 + 18 * τ) * G - 28 * τ * Z) + 6 * (t - σ) * G - 26.25 * l * Z + A + B := by
  intro τ
  unfold τ
  linarith only [mul_le_mul_of_nonneg_right he hG, ha, hb]

/-- Choice of the weak test parameter and the retained quadratic expression in (GP2). -/
theorem self_gp_reserve (a : 𝔼) (ha : ‖a‖ = 1) {y h : ℝ → ℝ}
    (hy : ContinuousOn y (Icc (-1) 1)) (hh : ContinuousOn h (Icc (-1) 1))
    {m p g R S α σ h₀ : ℝ} (hp : 0 ≤ p) (hp' : p ≤ 1)
    (hm : (0.28064 - 0.0365 * p) * p ≤ m) (hm' : m < 1)
    (hg : 0 ≤ g) (hR : 0 ≤ R) (hS : 0 ≤ S) (hs : S ≤ 1.03 * g)
    (hl : α ^ 2 ≤ 0.10) (hσ : σ ≤ 0.60 * g) (h₀n : 0 ≤ h₀) (h₀u : h₀ ≤ 0.021) :
    let ν := (μ).map (fun ξ : 𝕊 => (⟪(ξ : 𝔼), a⟫ : ℝ))
    let r := fun z : ℝ => Real.sqrt (1 - z ^ 2)
    let l := α ^ 2
    let t := (g + (0.05 + 0.19 * p ^ 2) + 0.08 * (R + 10 * l)) / (1 - m)
    let E := min 20 (2.625 + 10 / (1 + 5.5 * S) - 26.25 * l + 6 * (t - σ))
    let τ := E / 20
    let G := ∫ z, y z ^ 2 ∂ν
    let Z := ∫ z, (z * y z) ^ 2 ∂ν
    let H := ∫ z, h z ^ 2 ∂ν
    let A := 2 * α * ((∫ z, z * (selfWRW (r z) + 54) * y z ∂ν) -
      26.25 * l * (∫ z, z * (z ^ 2 - 1 / 3) * y z ∂ν) +
      h₀ * (∫ z, z * (r z * selfWRU (z ^ 2) - 22.5) * y z ∂ν))
    let B := 2 * α * (∫ z, r z * z * selfWRU (z ^ 2) * h z * y z ∂ν)
    0 ≤ τ ∧ τ ≤ 1 ∧
    (15 + 15.375 - 10 / (1 + 5.5 * S)) * G - (37 - 10 * p) * l * H - 0.177 * l ≤
      ((37 + 18 * τ) * G - 28 * τ * Z) + 6 * (t - σ) * G - 26.25 * l * Z + A + B := by
  intro ν r l t E τ G Z H A B
  obtain ⟨he, he'⟩ := self_gp_floor hp hp' hm hm' hg hR hS hs (sq_nonneg α) hl hσ
  have hE : 0 ≤ E := le_trans (by positivity) he
  have hE' : E ≤ 20 := min_le_left _ _
  have hG : 0 ≤ G := integral_nonneg fun z => sq_nonneg _
  have hA := self_gp_mixed a ha hy hl h₀n h₀u
  have hB := self_gp_cross a ha hy hh hp hp' he he'
  dsimp only at hB
  rw [neg_mul] at hB
  refine ⟨div_nonneg hE (by norm_num), by unfold τ; linarith only [hE'], ?_⟩
  exact gp_retain (E := E) (l := l) (p := p) (S := S) (t := t) (σ := σ)
    (Z := Z) (H := H) hG (min_le_right _ _) hA hB

end HarmonicMap
