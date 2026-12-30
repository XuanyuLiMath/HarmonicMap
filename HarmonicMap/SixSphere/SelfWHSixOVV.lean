module

public import HarmonicMap.SixSphere.SelfWHSixEval
public import HarmonicMap.Defs.SelfWHSix
import HarmonicMap.SixSphere.SelfAngularPoles
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Radius moments of the OVV coefficient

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

private theorem wh_six_ovv_square (a : 𝔼) (ha : ‖a‖ = 1) :
    let ν := (μ).map (fun ξ : 𝕊 => (⟪(ξ : 𝔼), a⟫ : ℝ))
    let r := fun t : ℝ => Real.sqrt (1 - t ^ 2)
    let M := 75 * Real.pi / 256
    (∫ t, selfWHSixOVV (r t) ^ 2 ∂ν) =
      968108209789684307 / 392392000000 - 8194882665472329 / 3136000000 * M := by
  intro ν r M
  have h := self_wh_six_eval a ha
      (74000864961 / 313600) (-2704833340317 / 1568000) (114073329715269 / 31360000)
      (-408421692273 / 320000) (-189862831309 / 128000) (1190575183047 / 5600000)
      (7722092792441 / 22400000) (946711353261 / 11200000) (116627027749 / 16000000)
      (45846603 / 160000) (187869363 / 4000000) 0 (314721 / 4000000) 0 0 0 0
  dsimp only at h
  refine Eq.trans ?_ (Eq.trans h ?_)
  · refine integral_congr_ae ?_
    filter_upwards with t
    dsimp only [selfWHSixOVV, selfWHSixL, selfWJCoeffV, selfWJD]
    unfold r
    ring
  unfold M
  norm_num [selfWRMoment]
  ring

private theorem wh_six_ovv_low (a : 𝔼) (ha : ‖a‖ = 1) :
    let ν := (μ).map (fun ξ : 𝕊 => (⟪(ξ : 𝔼), a⟫ : ℝ))
    let r := fun t : ℝ => Real.sqrt (1 - t ^ 2)
    let M := 75 * Real.pi / 256
    (∫ t, r t * selfWHSixOVV (r t) ∂ν) =
      22201841 / 19600 - 4429204643 / 4480000 * M := by
  intro ν r M
  have h := self_wh_six_eval a ha
      0 (-272031 / 560) (9943107 / 5600) (-399323 / 800) (-81723 / 160) (-334883 / 4000)
      0 (-561 / 2000) 0 0 0 0 0 0 0 0 0
  dsimp only at h
  refine Eq.trans ?_ (Eq.trans h ?_)
  · refine integral_congr_ae ?_
    filter_upwards with t
    dsimp only [selfWHSixOVV, selfWHSixL, selfWJCoeffV, selfWJD]
    unfold r
    ring
  unfold M
  norm_num [selfWRMoment]
  ring

private theorem wh_six_ovv_cubic (a : 𝔼) (ha : ‖a‖ = 1) :
    let ν := (μ).map (fun ξ : 𝕊 => (⟪(ξ : 𝔼), a⟫ : ℝ))
    let r := fun t : ℝ => Real.sqrt (1 - t ^ 2)
    let M := 75 * Real.pi / 256
    (∫ t, (t ^ 2 - 1 / 9) * r t * selfWHSixOVV (r t) ∂ν) =
      27241 / 3465 - 2197051 / 40320000 * M := by
  intro ν r M
  have h := self_wh_six_eval a ha
      0 (-90677 / 210) (3314369 / 2100) (1060351 / 25200) (-37456801 / 16800)
      (15290471 / 36000) (81723 / 160) (1001657 / 12000) 0 (561 / 2000) 0 0 0 0 0 0 0
  dsimp only at h
  refine Eq.trans ?_ (Eq.trans h ?_)
  · refine integral_congr_ae ?_
    filter_upwards [(self_angular_poles a ha).1] with t ht
    have hx : t ^ 2 = 1 - r t ^ 2 := by
      rw [show r t ^ 2 = 1 - t ^ 2 from Real.sq_sqrt ht.le, sub_sub_cancel]
    change (t ^ 2 - 1 / 9) * r t * selfWHSixOVV (r t) = _
    conv_lhs => rw [hx]
    dsimp only [selfWHSixOVV, selfWHSixL, selfWJCoeffV, selfWJD]
    unfold r
    ring
  unfold M
  norm_num [selfWRMoment]
  ring

/-- Exact moment data for the OVV coefficient of (WH6). -/
theorem self_wh_six_ovv (a : 𝔼) (ha : ‖a‖ = 1) :
    let ν := (μ).map (fun ξ : 𝕊 => (⟪(ξ : 𝔼), a⟫ : ℝ))
    let r := fun t : ℝ => Real.sqrt (1 - t ^ 2)
    let M := 75 * Real.pi / 256
    (∫ t, selfWHSixOVV (r t) ^ 2 ∂ν) =
      968108209789684307 / 392392000000 - 8194882665472329 / 3136000000 * M ∧
    (∫ t, r t * selfWHSixOVV (r t) ∂ν) =
      22201841 / 19600 - 4429204643 / 4480000 * M ∧
    (∫ t, (t ^ 2 - 1 / 9) * r t * selfWHSixOVV (r t) ∂ν) =
      27241 / 3465 - 2197051 / 40320000 * M := by
  intro ν r M
  exact ⟨wh_six_ovv_square a ha, wh_six_ovv_low a ha, wh_six_ovv_cubic a ha⟩

end HarmonicMap
