module

public import HarmonicMap.SixSphere.SelfAWTwoSources
public import HarmonicMap.SixSphere.SelfWRFourCentered
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.Ring

/-!
# The squared radial sources on the matched link

III.4C.3, (4C.6) of `main.tex`. The projections of the smooth
weak component determine both remainders.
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

/-- Integrated reserve for the direction θ in the matched coordinates. -/
theorem self_aw_two_applied {u : 𝔼 → 𝔼} (hu : IsSmoothLink 6 6 u)
    {e g : OrthonormalBasis (Fin 7) ℝ 𝔼} {α : Fin 7 → ℝ}
    (hA : ∀ i, firstHarmonic u (e i) = α i • g i) :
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
    let η := fun t => f t - selfWRSixF b Y (t ^ 2)
    let α₇ := α (Fin.last 6)
    let e₀ := fun t => O t - α₇ * t
    let A := fun t => f t + selfAWC (-1) b Y (t ^ 2) / 108
    let D := fun t => O t - α₇ * t * selfAWU (-1) (t ^ 2) / 108
    Integrable (fun t => 50.61 / 37 * A t ^ 2 + 50.61 / 52 * D t ^ 2) ν ∧
    (∫ t, 50.61 / 37 * A t ^ 2 + 50.61 / 52 * D t ^ 2 ∂ν) ≤
      0.311 * b ^ 2 + 0.35 * v ^ 2 + 1.4 * (∫ t, η t ^ 2 ∂ν) +
        (∫ t, e₀ t ^ 2 ∂ν) + 0.08 * α₇ ^ 2 := by
  intro B a ν r X y b₀ f μ b v Y O η α₇ e₀ A D
  obtain ⟨hf, ho, hz, hm, hq⟩ := self_wr_four_centered hu hA
  change ContinuousOn f (Icc (-1) 1) at hf
  change ContinuousOn O (Icc (-1) 1) at ho
  have hη : ContinuousOn η (Icc (-1) 1) := by
    unfold η selfWRSixF
    fun_prop
  have he : ContinuousOn e₀ (Icc (-1) 1) := by
    unfold e₀
    fun_prop
  have ha : A = fun t => selfWRSixF b Y (t ^ 2) + selfAWC (-1) b Y (t ^ 2) / 108 + η t := by
    funext t
    unfold A η
    ring
  have hd : D = fun t => α₇ * t * (1 - selfAWU (-1) (t ^ 2) / 108) + e₀ t := by
    funext t
    unfold D e₀
    ring
  rw [ha, hd]
  exact self_aw_two_sources a (e.norm_eq_one _) b v α₇ hη he hm hq hz

end HarmonicMap
