module

public import HarmonicMap.SixSphere.SelfWHSixEval
public import HarmonicMap.Defs.SelfWHSix
import HarmonicMap.SixSphere.SelfAngularPoles
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Radius moments of the OVB coefficient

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

private theorem wh_six_ovb_square (a : 𝔼) (ha : ‖a‖ = 1) :
    let ν := (μ).map (fun ξ : 𝕊 => (⟪(ξ : 𝔼), a⟫ : ℝ))
    let r := fun t : ℝ => Real.sqrt (1 - t ^ 2)
    let M := 75 * Real.pi / 256
    (∫ t, selfWHSixOVB (r t) ^ 2 ∂ν) =
      1269521151642807550649 / 8946537600000000 - 79263028310109091953 / 642252800000000 * M := by
  intro ν r M
  have h := self_wh_six_eval a ha
      (7704382808329 / 31360000) (155312359802259 / 313600000)
      (-4265416214256791 / 12544000000) (-200800887604083 / 128000000)
      (-13733102609457 / 25600000) (5969730923733699 / 4480000000)
      (41010146249280659 / 35840000000) (-859049411425491 / 17920000000)
      (-10015701468993149 / 25600000000) (-53374989074373 / 128000000)
      (1147994799459843 / 25600000000) (3044432432223 / 102400000)
      (1233451469570301 / 25600000000) (214496667 / 2048000) (413168046291 / 1280000000)
      0 (138791961 / 256000000)
  dsimp only at h
  refine Eq.trans ?_ (Eq.trans h ?_)
  · refine integral_congr_ae ?_
    filter_upwards with t
    dsimp only [selfWHSixOVB, selfWHSixL, selfWJCoeffV, selfWJD]
    unfold r
    ring
  unfold M
  norm_num [selfWRMoment]
  ring

private theorem wh_six_ovb_low (a : 𝔼) (ha : ‖a‖ = 1) :
    let ν := (μ).map (fun ξ : 𝕊 => (⟪(ξ : 𝔼), a⟫ : ℝ))
    let r := fun t : ℝ => Real.sqrt (1 - t ^ 2)
    let M := 75 * Real.pi / 256
    (∫ t, r t * selfWHSixOVB (r t) ∂ν) =
      -1170483869 / 4312000 + 37089457859 / 179200000 * M := by
  intro ν r M
  have h := self_wh_six_eval a ha
      0 (2775677 / 5600) (55954767 / 112000) (-9516793 / 16000) (-6291051 / 6400)
      (14840419 / 160000) (18207 / 256) (35070711 / 160000) 0 (11781 / 16000) 0 0 0 0 0
      0 0
  dsimp only at h
  refine Eq.trans ?_ (Eq.trans h ?_)
  · refine integral_congr_ae ?_
    filter_upwards with t
    dsimp only [selfWHSixOVB, selfWHSixL, selfWJCoeffV, selfWJD]
    unfold r
    ring
  unfold M
  norm_num [selfWRMoment]
  ring

private theorem wh_six_ovb_cubic (a : 𝔼) (ha : ‖a‖ = 1) :
    let ν := (μ).map (fun ξ : 𝕊 => (⟪(ξ : 𝔼), a⟫ : ℝ))
    let r := fun t : ℝ => Real.sqrt (1 - t ^ 2)
    let M := 75 * Real.pi / 256
    (∫ t, (t ^ 2 - 1 / 9) * r t * selfWHSixOVB (r t) ∂ν) =
      24226721 / 1801800 + 223727676371 / 51609600000 * M := by
  intro ν r M
  have h := self_wh_six_eval a ha
      0 (2775677 / 6300) (18651589 / 42000) (-258140567 / 252000) (-461446681 / 336000)
      (487617361 / 720000) (6695651 / 6400) (49000639 / 480000) (-18207 / 256)
      (-34965991 / 160000) 0 (-11781 / 16000) 0 0 0 0 0
  dsimp only at h
  refine Eq.trans ?_ (Eq.trans h ?_)
  · refine integral_congr_ae ?_
    filter_upwards [(self_angular_poles a ha).1] with t ht
    have hx : t ^ 2 = 1 - r t ^ 2 := by
      rw [show r t ^ 2 = 1 - t ^ 2 from Real.sq_sqrt ht.le, sub_sub_cancel]
    change (t ^ 2 - 1 / 9) * r t * selfWHSixOVB (r t) = _
    conv_lhs => rw [hx]
    dsimp only [selfWHSixOVB, selfWHSixL, selfWJCoeffV, selfWJD]
    unfold r
    ring
  unfold M
  norm_num [selfWRMoment]
  ring

/-- Exact moment data for the OVB coefficient of (WH6). -/
theorem self_wh_six_ovb (a : 𝔼) (ha : ‖a‖ = 1) :
    let ν := (μ).map (fun ξ : 𝕊 => (⟪(ξ : 𝔼), a⟫ : ℝ))
    let r := fun t : ℝ => Real.sqrt (1 - t ^ 2)
    let M := 75 * Real.pi / 256
    (∫ t, selfWHSixOVB (r t) ^ 2 ∂ν) =
      1269521151642807550649 / 8946537600000000 - 79263028310109091953 / 642252800000000 * M ∧
    (∫ t, r t * selfWHSixOVB (r t) ∂ν) =
      -1170483869 / 4312000 + 37089457859 / 179200000 * M ∧
    (∫ t, (t ^ 2 - 1 / 9) * r t * selfWHSixOVB (r t) ∂ν) =
      24226721 / 1801800 + 223727676371 / 51609600000 * M := by
  intro ν r M
  exact ⟨wh_six_ovb_square a ha, wh_six_ovb_low a ha, wh_six_ovb_cubic a ha⟩

end HarmonicMap
