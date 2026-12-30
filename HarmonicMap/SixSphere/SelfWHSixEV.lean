module

public import HarmonicMap.SixSphere.SelfWHSixEval
public import HarmonicMap.Defs.SelfWHSix
import HarmonicMap.SixSphere.SelfAngularPoles
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Radius moments of the EV coefficient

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

private theorem wh_six_ev_square (a : 𝔼) (ha : ‖a‖ = 1) :
    let ν := (μ).map (fun ξ : 𝕊 => (⟪(ξ : 𝔼), a⟫ : ℝ))
    let r := fun t : ℝ => Real.sqrt (1 - t ^ 2)
    let M := 75 * Real.pi / 256
    (∫ t, t ^ 2 * selfWHSixEV (r t) ^ 2 ∂ν) =
      1112964799673784133 / 30692101440000 - 12075462933443921 / 335872000000 * M := by
  intro ν r M
  have h := self_wh_six_eval a ha
      (42627841 / 1600) (-115076765449 / 656000) (317366969700041 / 1075840000)
      (997440609867 / 13120000) (-168520059077903 / 537920000) (976015595717 / 65600000)
      (306143202977 / 32800000) (5822284260191 / 65600000) (-84992437533 / 8000000)
      (-276829266993 / 65600000) (-112299175297 / 16000000) (-486387 / 32000)
      (-93777321 / 2000000) 0 (-314721 / 4000000) 0 0
  dsimp only at h
  refine Eq.trans ?_ (Eq.trans h ?_)
  · refine integral_congr_ae ?_
    filter_upwards [(self_angular_poles a ha).1] with t ht
    have hx : t ^ 2 = 1 - r t ^ 2 := by
      rw [show r t ^ 2 = 1 - t ^ 2 from Real.sq_sqrt ht.le, sub_sub_cancel]
    change t ^ 2 * selfWHSixEV (r t) ^ 2 = _
    conv_lhs => rw [hx]
    dsimp only [selfWHSixEV, selfWJCoeffV, selfWJD]
    unfold r
    ring
  unfold M
  norm_num [selfWRMoment]
  ring

private theorem wh_six_ev_low (a : 𝔼) (ha : ‖a‖ = 1) :
    let ν := (μ).map (fun ξ : 𝕊 => (⟪(ξ : 𝔼), a⟫ : ℝ))
    let r := fun t : ℝ => Real.sqrt (1 - t ^ 2)
    let M := 75 * Real.pi / 256
    (∫ t, t ^ 2 * r t * selfWHSixEV (r t) ∂ν) =
      186770891 / 3788400 - 11111819 / 320000 * M := by
  intro ν r M
  have h := self_wh_six_eval a ha
      0 (-6529 / 40) (17625481 / 32800) (50007 / 800) (-4628539 / 8200) (33991 / 2000)
      (867 / 32) (333761 / 4000) 0 (561 / 2000) 0 0 0 0 0 0 0
  dsimp only at h
  refine Eq.trans ?_ (Eq.trans h ?_)
  · refine integral_congr_ae ?_
    filter_upwards [(self_angular_poles a ha).1] with t ht
    have hx : t ^ 2 = 1 - r t ^ 2 := by
      rw [show r t ^ 2 = 1 - t ^ 2 from Real.sq_sqrt ht.le, sub_sub_cancel]
    change t ^ 2 * r t * selfWHSixEV (r t) = _
    conv_lhs => rw [hx]
    dsimp only [selfWHSixEV, selfWJCoeffV, selfWJD]
    unfold r
    ring
  unfold M
  norm_num [selfWRMoment]
  ring

/-- Exact moment data for the EV coefficient of (WH6). -/
theorem self_wh_six_ev (a : 𝔼) (ha : ‖a‖ = 1) :
    let ν := (μ).map (fun ξ : 𝕊 => (⟪(ξ : 𝔼), a⟫ : ℝ))
    let r := fun t : ℝ => Real.sqrt (1 - t ^ 2)
    let M := 75 * Real.pi / 256
    (∫ t, t ^ 2 * selfWHSixEV (r t) ^ 2 ∂ν) =
      1112964799673784133 / 30692101440000 - 12075462933443921 / 335872000000 * M ∧
    (∫ t, t ^ 2 * r t * selfWHSixEV (r t) ∂ν) =
      186770891 / 3788400 - 11111819 / 320000 * M := by
  intro ν r M
  exact ⟨wh_six_ev_square a ha, wh_six_ev_low a ha⟩

end HarmonicMap
