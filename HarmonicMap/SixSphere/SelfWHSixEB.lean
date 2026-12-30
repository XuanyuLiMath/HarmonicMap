module

public import HarmonicMap.SixSphere.SelfWHSixEval
public import HarmonicMap.Defs.SelfWHSix
import HarmonicMap.SixSphere.SelfAngularPoles
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Radius moments of the EB coefficient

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

private theorem wh_six_eb_square (a : 𝔼) (ha : ‖a‖ = 1) :
    let ν := (μ).map (fun ξ : 𝕊 => (⟪(ξ : 𝔼), a⟫ : ℝ))
    let r := fun t : ℝ => Real.sqrt (1 - t ^ 2)
    let M := 75 * Real.pi / 256
    (∫ t, t ^ 2 * selfWHSixEB (r t) ^ 2 ∂ν) =
      1501866439502698063 / 456727700000000 - 1063508915927929 / 671744000000 * M := by
  intro ν r M
  have h := self_wh_six_eval a ha
      (18060940881 / 160000) (-1009132477239 / 16400000)
      (-3164533330369777 / 13448000000) (161996799174391 / 1640000000)
      (-17114212896725079 / 2689600000000) (1172542975041 / 164000000)
      (606299973002390731 / 2689600000000) (-18712954422343 / 410000000)
      (-47817691870843079 / 1344800000000) (1022996784633 / 820000000)
      (-49015314678293 / 800000000) (-631416159 / 328000000) (322311943173 / 1600000000)
      0 (-264680361 / 1600000000) 0 0
  dsimp only at h
  refine Eq.trans ?_ (Eq.trans h ?_)
  · refine integral_congr_ae ?_
    filter_upwards [(self_angular_poles a ha).1] with t ht
    have hx : t ^ 2 = 1 - r t ^ 2 := by
      rw [show r t ^ 2 = 1 - t ^ 2 from Real.sq_sqrt ht.le, sub_sub_cancel]
    change t ^ 2 * selfWHSixEB (r t) ^ 2 = _
    conv_lhs => rw [hx]
    dsimp only [selfWHSixEB, selfWJCoeffB, selfWJD]
    unfold r
    ring
  unfold M
  norm_num [selfWRMoment]
  ring

private theorem wh_six_eb_low (a : 𝔼) (ha : ‖a‖ = 1) :
    let ν := (μ).map (fun ξ : 𝕊 => (⟪(ξ : 𝔼), a⟫ : ℝ))
    let r := fun t : ℝ => Real.sqrt (1 - t ^ 2)
    let M := 75 * Real.pi / 256
    (∫ t, t ^ 2 * r t * selfWHSixEB (r t) ∂ν) =
      -81045779 / 9471000 + 44773589 / 5120000 * M := by
  intro ν r M
  have h := self_wh_six_eval a ha
      0 (134391 / 400) (-7508929 / 82000) (-21226579 / 40000) (962873 / 10250)
      (-422019 / 8000) (-38811 / 16400) (9913843 / 40000) 0 (-16269 / 40000) 0 0 0 0 0 0
      0
  dsimp only at h
  refine Eq.trans ?_ (Eq.trans h ?_)
  · refine integral_congr_ae ?_
    filter_upwards [(self_angular_poles a ha).1] with t ht
    have hx : t ^ 2 = 1 - r t ^ 2 := by
      rw [show r t ^ 2 = 1 - t ^ 2 from Real.sq_sqrt ht.le, sub_sub_cancel]
    change t ^ 2 * r t * selfWHSixEB (r t) = _
    conv_lhs => rw [hx]
    dsimp only [selfWHSixEB, selfWJCoeffB, selfWJD]
    unfold r
    ring
  unfold M
  norm_num [selfWRMoment]
  ring

/-- Exact moment data for the EB coefficient of (WH6). -/
theorem self_wh_six_eb (a : 𝔼) (ha : ‖a‖ = 1) :
    let ν := (μ).map (fun ξ : 𝕊 => (⟪(ξ : 𝔼), a⟫ : ℝ))
    let r := fun t : ℝ => Real.sqrt (1 - t ^ 2)
    let M := 75 * Real.pi / 256
    (∫ t, t ^ 2 * selfWHSixEB (r t) ^ 2 ∂ν) =
      1501866439502698063 / 456727700000000 - 1063508915927929 / 671744000000 * M ∧
    (∫ t, t ^ 2 * r t * selfWHSixEB (r t) ∂ν) =
      -81045779 / 9471000 + 44773589 / 5120000 * M := by
  intro ν r M
  exact ⟨wh_six_eb_square a ha, wh_six_eb_low a ha⟩

end HarmonicMap
