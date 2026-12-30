module

public import HarmonicMap.SixSphere.SelfWHSixEval
public import HarmonicMap.Defs.SelfWHSix
import HarmonicMap.SixSphere.SelfAngularPoles
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Radius moments of the OBB coefficient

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

private theorem wh_six_obb_square (a : 𝔼) (ha : ‖a‖ = 1) :
    let ν := (μ).map (fun ξ : 𝕊 => (⟪(ξ : 𝔼), a⟫ : ℝ))
    let r := fun t : ℝ => Real.sqrt (1 - t ^ 2)
    let M := 75 * Real.pi / 256
    (∫ t, selfWHSixOBB (r t) ^ 2 ∂ν) =
      73105289340234598649 / 11522056000000000 + 143410675473629626803 / 64225280000000000 * M := by
  intro ν r M
  have h := self_wh_six_eval a ha
      (928702281296689 / 3136000000) (-1284735220382967 / 7840000000)
      (-190795850007162889 / 156800000000) (69003623732068089 / 112000000000)
      (5490212808402407147 / 4480000000000) (-66356164086933471 / 112000000000)
      (3438902165748418979 / 4480000000000) (-68459799675613611 / 448000000000)
      (-3818276782939152839 / 2560000000000) (4181169242721357 / 12800000000)
      (4930474636279533 / 640000000000) (-61487319836187 / 2560000000)
      (541392275580114177 / 1280000000000) (19737404379 / 512000000)
      (-1388722214187 / 1000000000) 0 (116724039201 / 102400000000)
  dsimp only at h
  refine Eq.trans ?_ (Eq.trans h ?_)
  · refine integral_congr_ae ?_
    filter_upwards with t
    dsimp only [selfWHSixOBB, selfWHSixL, selfWJCoeffB, selfWJD]
    unfold r
    ring
  unfold M
  norm_num [selfWRMoment]
  ring

private theorem wh_six_obb_low (a : 𝔼) (ha : ‖a‖ = 1) :
    let ν := (μ).map (fun ξ : 𝕊 => (⟪(ξ : 𝔼), a⟫ : ℝ))
    let r := fun t : ℝ => Real.sqrt (1 - t ^ 2)
    let M := 75 * Real.pi / 256
    (∫ t, r t * selfWHSixOBB (r t) ∂ν) =
      535471997 / 10780000 + 139575006113 / 7168000000 * M := by
  intro ν r M
  have h := self_wh_six_eval a ha
      0 (30474617 / 56000) (-42157551 / 280000) (-911064389 / 800000) (4015851 / 16000)
      (6084227 / 1600000) (-57771 / 3200) (4064763 / 6250) 0 (-341649 / 320000) 0 0 0 0
      0 0 0
  dsimp only at h
  refine Eq.trans ?_ (Eq.trans h ?_)
  · refine integral_congr_ae ?_
    filter_upwards with t
    dsimp only [selfWHSixOBB, selfWHSixL, selfWJCoeffB, selfWJD]
    unfold r
    ring
  unfold M
  norm_num [selfWRMoment]
  ring

private theorem wh_six_obb_cubic (a : 𝔼) (ha : ‖a‖ = 1) :
    let ν := (μ).map (fun ξ : 𝕊 => (⟪(ξ : 𝔼), a⟫ : ℝ))
    let r := fun t : ℝ => Real.sqrt (1 - t ^ 2)
    let M := 75 * Real.pi / 256
    (∫ t, (t ^ 2 - 1 / 9) * r t * selfWHSixOBB (r t) ∂ν) =
      -2210903 / 643500 - 49963927103 / 1032192000000 * M := by
  intro ν r M
  have h := self_wh_six_eval a ha
      0 (30474617 / 63000) (-14052517 / 105000) (-19611690271 / 12600000)
      (313879033 / 840000) (8223916409 / 7200000) (-4272611 / 16000)
      (2756625527 / 4800000) (57771 / 3200) (-130262221 / 200000) 0 (341649 / 320000) 0
      0 0 0 0
  dsimp only at h
  refine Eq.trans ?_ (Eq.trans h ?_)
  · refine integral_congr_ae ?_
    filter_upwards [(self_angular_poles a ha).1] with t ht
    have hx : t ^ 2 = 1 - r t ^ 2 := by
      rw [show r t ^ 2 = 1 - t ^ 2 from Real.sq_sqrt ht.le, sub_sub_cancel]
    change (t ^ 2 - 1 / 9) * r t * selfWHSixOBB (r t) = _
    conv_lhs => rw [hx]
    dsimp only [selfWHSixOBB, selfWHSixL, selfWJCoeffB, selfWJD]
    unfold r
    ring
  unfold M
  norm_num [selfWRMoment]
  ring

/-- Exact moment data for the OBB coefficient of (WH6). -/
theorem self_wh_six_obb (a : 𝔼) (ha : ‖a‖ = 1) :
    let ν := (μ).map (fun ξ : 𝕊 => (⟪(ξ : 𝔼), a⟫ : ℝ))
    let r := fun t : ℝ => Real.sqrt (1 - t ^ 2)
    let M := 75 * Real.pi / 256
    (∫ t, selfWHSixOBB (r t) ^ 2 ∂ν) =
      73105289340234598649 / 11522056000000000 + 143410675473629626803 / 64225280000000000 * M ∧
    (∫ t, r t * selfWHSixOBB (r t) ∂ν) =
      535471997 / 10780000 + 139575006113 / 7168000000 * M ∧
    (∫ t, (t ^ 2 - 1 / 9) * r t * selfWHSixOBB (r t) ∂ν) =
      -2210903 / 643500 - 49963927103 / 1032192000000 * M := by
  intro ν r M
  exact ⟨wh_six_obb_square a ha, wh_six_obb_low a ha, wh_six_obb_cubic a ha⟩

end HarmonicMap
