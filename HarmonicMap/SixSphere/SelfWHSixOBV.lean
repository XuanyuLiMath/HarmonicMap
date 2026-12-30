module

public import HarmonicMap.SixSphere.SelfWHSixEval
public import HarmonicMap.Defs.SelfWHSix
import HarmonicMap.SixSphere.SelfAngularPoles
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Radius moments of the OBV coefficient

III.4F.2 of `main.tex`. For (WH6) use the radius moments directly for the
squared norm and the pairings with the low modes.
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

private theorem wh_six_obv_square (a : 𝔼) (ha : ‖a‖ = 1) :
    let ν := (μ).map (fun ξ : 𝕊 => (⟪(ξ : 𝔼), a⟫ : ℝ))
    let r := fun t : ℝ => Real.sqrt (1 - t ^ 2)
    let M := 75 * Real.pi / 256
    (∫ t, selfWHSixOBV (r t) ^ 2 ∂ν) =
      174150655483022311 / 2942940000000 - 117142213469266833 / 2508800000000 * M := by
  intro ν r M
  have h := self_wh_six_eval a ha
      (1205575452169 / 7840000) (-8009783323377 / 19600000) (67907746323271 / 392000000)
      (114535592793609 / 280000000) (-6141821561961513 / 11200000000)
      (43136068764759 / 280000000) (582667293933461 / 2800000000)
      (-47991290266869 / 280000000) (38162498721887 / 800000000) (77136231627 / 8000000)
      (62372184297 / 400000000) (-3074841 / 200000) (264680361 / 1600000000) 0 0 0 0
  dsimp only at h
  refine Eq.trans ?_ (Eq.trans h ?_)
  · refine integral_congr_ae ?_
    filter_upwards with t
    dsimp only [selfWHSixOBV, selfWHSixL, selfWJCoeffB, selfWJD]
    unfold r
    ring
  unfold M
  norm_num [selfWRMoment]
  ring

private theorem wh_six_obv_low (a : 𝔼) (ha : ‖a‖ = 1) :
    let ν := (μ).map (fun ξ : 𝕊 => (⟪(ξ : 𝔼), a⟫ : ℝ))
    let r := fun t : ℝ => Real.sqrt (1 - t ^ 2)
    let M := 75 * Real.pi / 256
    (∫ t, r t * selfWHSixOBV (r t) ∂ν) =
      -101979763 / 539000 + 7878111597 / 89600000 * M := by
  intro ν r M
  have h := self_wh_six_eval a ha
      0 (1097987 / 2800) (-7294971 / 14000) (-5012479 / 40000) (142023 / 400)
      (-4948787 / 20000) (-189 / 10) (16269 / 40000) 0 0 0 0 0 0 0 0 0
  dsimp only at h
  refine Eq.trans ?_ (Eq.trans h ?_)
  · refine integral_congr_ae ?_
    filter_upwards with t
    dsimp only [selfWHSixOBV, selfWHSixL, selfWJCoeffB, selfWJD]
    unfold r
    ring
  unfold M
  norm_num [selfWRMoment]
  ring

private theorem wh_six_obv_cubic (a : 𝔼) (ha : ‖a‖ = 1) :
    let ν := (μ).map (fun ξ : 𝕊 => (⟪(ξ : 𝔼), a⟫ : ℝ))
    let r := fun t : ℝ => Real.sqrt (1 - t ^ 2)
    let M := 75 * Real.pi / 256
    (∫ t, (t ^ 2 - 1 / 9) * r t * selfWHSixOBV (r t) ∂ν) =
      -161438 / 32175 + 2162184149 / 179200000 * M := by
  intro ν r M
  have h := self_wh_six_eval a ha
      0 (1097987 / 3150) (-2431657 / 5250) (-317221781 / 630000) (35140393 / 42000)
      (-34068281 / 360000) (-148743 / 400) (14868053 / 60000) (189 / 10)
      (-16269 / 40000) 0 0 0 0 0 0 0
  dsimp only at h
  refine Eq.trans ?_ (Eq.trans h ?_)
  · refine integral_congr_ae ?_
    filter_upwards [(self_angular_poles a ha).1] with t ht
    have hx : t ^ 2 = 1 - r t ^ 2 := by
      rw [show r t ^ 2 = 1 - t ^ 2 from Real.sq_sqrt ht.le, sub_sub_cancel]
    change (t ^ 2 - 1 / 9) * r t * selfWHSixOBV (r t) = _
    conv_lhs => rw [hx]
    dsimp only [selfWHSixOBV, selfWHSixL, selfWJCoeffB, selfWJD]
    unfold r
    ring
  unfold M
  norm_num [selfWRMoment]
  ring

/-- Exact moment data for the OBV coefficient of (WH6). -/
theorem self_wh_six_obv (a : 𝔼) (ha : ‖a‖ = 1) :
    let ν := (μ).map (fun ξ : 𝕊 => (⟪(ξ : 𝔼), a⟫ : ℝ))
    let r := fun t : ℝ => Real.sqrt (1 - t ^ 2)
    let M := 75 * Real.pi / 256
    (∫ t, selfWHSixOBV (r t) ^ 2 ∂ν) =
      174150655483022311 / 2942940000000 - 117142213469266833 / 2508800000000 * M ∧
    (∫ t, r t * selfWHSixOBV (r t) ∂ν) =
      -101979763 / 539000 + 7878111597 / 89600000 * M ∧
    (∫ t, (t ^ 2 - 1 / 9) * r t * selfWHSixOBV (r t) ∂ν) =
      -161438 / 32175 + 2162184149 / 179200000 * M := by
  intro ν r M
  exact ⟨wh_six_obv_square a ha, wh_six_obv_low a ha, wh_six_obv_cubic a ha⟩

end HarmonicMap
