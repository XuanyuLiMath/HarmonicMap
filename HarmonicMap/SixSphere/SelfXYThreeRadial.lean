module

public import HarmonicMap.SixSphere.SelfAWTwoApplied
public import HarmonicMap.SixSphere.SelfXYThreeMass
public import HarmonicMap.SixSphere.SelfXYThreePrice
import HarmonicMap.SixSphere.SelfWRRegular
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Charging the radial sources to the weak component

III.4C.4 of `main.tex`. Use the exact squared mass of the
angular average for the last subtraction in (XY3a).
-/

open MeasureTheory Set
open scoped RealInnerProductSpace

public section

namespace HarmonicMap

local notation "𝔼" => EuclideanSpace ℝ (Fin 7)
local notation "𝕊" => Metric.sphere (0 : 𝔼) 1
local notation "μₛ" => sphereMeasure 𝔼
local notation "𝔽" => EuclideanSpace ℝ (Fin 6)
local notation "𝕋" => Metric.sphere (0 : 𝔽) 1
local notation "σ" => sphereMeasure 𝔽

/-- The radial part of (XY3a) with the two squared sources from (AW2). -/
theorem self_xy_three_radial {u : 𝔼 → 𝔼} (hu : IsSmoothLink 6 6 u)
    {e g : OrthonormalBasis (Fin 7) ℝ 𝔼} {α : Fin 7 → ℝ}
    (hA : ∀ i, firstHarmonic u (e i) = α i • g i) (S : ℝ)
    (hl : α (Fin.last 6) ^ 2 ≤ 0.10) :
    let B := fun y : 𝔽 => ∑ i : Fin 6, (y i : ℝ) • e i.castSucc
    let a := e (Fin.last 6)
    let ν := (μₛ).map (fun ξ : 𝕊 => (⟪(ξ : 𝔼), a⟫ : ℝ))
    let r := fun z : ℝ => Real.sqrt (1 - z ^ 2)
    let X := fun (z : ℝ) (η : 𝕋) => B (r z • (η : 𝔽)) + z • a
    let y := fun t => ∫ η, ⟪u (X t η), g (Fin.last 6)⟫ ∂σ
    let b₀ := (14 : ℝ) • (∫ ξ, (⟪(ξ : 𝔼), a⟫ ^ 2 - 1 / 7) • u ξ ∂μₛ)
    let f := fun t => (y t + y (-t)) / 2
    let μ := ⟪sphereAverage u, g (Fin.last 6)⟫
    let b := ⟪b₀, g (Fin.last 6)⟫
    let v := μ + 0.2 * b
    let Y := 10 * v
    let O := fun t => (y t - y (-t)) / 2
    let η := fun t => f t - (μ + 21 / 8 * (t ^ 2 - 1 / 7) * b)
    let α₇ := α (Fin.last 6)
    let e₀ := fun t => O t - α₇ * t
    let A := fun t => f t + selfAWC (-1) b Y (t ^ 2) / 108
    let D := fun t => O t - α₇ * t * selfAWU (-1) (t ^ 2) / 108
    let l := α₇ ^ 2
    let R := (0.15 * b ^ 2 + 6.5 * μ ^ 2) / 0.03857
    let τ := R / (1 - 1.63 * l)
    let H := ∫ t, η t ^ 2 ∂ν
    let E := ∫ t, e₀ t ^ 2 ∂ν
    let J := 15.375 - 10 / (1 + 5.5 * S)
    0.005 * b ^ 2 + 31 * v ^ 2 + (7.324 - 2.17 * R) * H + 13.6 * (1 - τ) * E +
      J * E - 0.13 * l ≤
    0.405 * b ^ 2 + 39.8 * v ^ 2 + (18.57 - 2.17 * R) * H + (15 + J) * E -
      70 * l * v ^ 2 - 9.5 * H - (10 * τ + 3.6 * R) * E -
      (∫ t, 50.61 / 37 * A t ^ 2 + 50.61 / 52 * D t ^ 2 ∂ν) - 0.346 * (∫ t, y t ^ 2 ∂ν) := by
  intro B a ν r X y b₀ f μ b v Y O η α₇ e₀ A D l R τ H E J
  have ha : ‖a‖ = 1 := e.norm_eq_one _
  obtain ⟨hy, -, -⟩ := self_wr_regular hu e g
  obtain ⟨-, -, hz, h₀, hq⟩ := self_wr_four_centered hu hA
  have hm := self_xy_three_mass a ha hy b v α₇ h₀ hq hz
  have hs := (self_aw_two_applied hu hA).2
  let η' := fun t => f t - selfWRSixF b Y (t ^ 2)
  have hη : η = η' := by
    funext t
    unfold η η' selfWRSixF Y v
    ring
  have hr : 0 ≤ R := by unfold R; positivity
  have hr' := self_xy_three_ratio (sq_nonneg α₇) hl hr
  unfold H
  rw [hη]
  have hp := self_xy_three_price b v α₇ l R τ S (∫ t, η' t ^ 2 ∂ν) E hl rfl hr'
    (integral_nonneg fun _ => sq_nonneg _) (integral_nonneg fun _ => sq_nonneg _)
  exact hp.trans (sub_le_sub (sub_le_sub_left hs _) (mul_le_mul_of_nonneg_left hm.le
    (by norm_num : (0 : ℝ) ≤ 0.346)))

end HarmonicMap
