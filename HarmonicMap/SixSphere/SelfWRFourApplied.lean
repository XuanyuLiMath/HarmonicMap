module

public import HarmonicMap.SixSphere.SelfWRFourBound
public import HarmonicMap.SixSphere.SelfGPTrace
import HarmonicMap.SixSphere.SelfWRFourProfiles
import HarmonicMap.SixSphere.SelfWRFourCentered
import Mathlib.Tactic.Ring

/-!
# The weak odd average of the smooth link

III.4B.4–6, (WR4) of `main.tex`. The low moments are the same
seventh components and the trace is the same even profile as in (GP2).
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

/-- (WR4) with the actual trace mean and weak budget of the singular frame. -/
theorem self_wr_four_applied {u : 𝔼 → 𝔼} (hu : IsSmoothLink 6 6 u)
    {e g : OrthonormalBasis (Fin 7) ℝ 𝔼} {α : Fin 7 → ℝ}
    (hA : ∀ i, firstHarmonic u (e i) = α i • g i) (p : ℝ) :
    let B := fun y : 𝔽 => ∑ i : Fin 6, (y i : ℝ) • e i.castSucc
    let a := e (Fin.last 6)
    let ν := (μₛ).map (fun ξ : 𝕊 => (⟪(ξ : 𝔼), a⟫ : ℝ))
    let r := fun z : ℝ => Real.sqrt (1 - z ^ 2)
    let X := fun (z : ℝ) (η : 𝕋) => B (r z • (η : 𝔽)) + z • a
    let Ω := fun η : 𝔽 => ∑ i : Fin 6, (η i : ℝ) • g i.castSucc
    let F := fun t => ∫ η, ⟪u (X t η), Ω (η : 𝔽)⟫ ∂σ
    let y := fun t => ∫ η, ⟪u (X t η), g (Fin.last 6)⟫ ∂σ
    let M := 75 * Real.pi / 256
    let ε := M - (∑ i : Fin 6, α i.castSucc) / 7
    let h := fun t => 1 - (F t + F (-t)) / 2 - ε / M
    let b₀ := (14 : ℝ) • (∫ ξ, (⟪(ξ : 𝔼), a⟫ ^ 2 - 1 / 7) • u ξ ∂μₛ)
    let h₀ := ε / M
    let f := fun t => (y t + y (-t)) / 2
    let μ := ⟪sphereAverage u, g (Fin.last 6)⟫
    let b := ⟪b₀, g (Fin.last 6)⟫
    let v := μ + 0.2 * b
    let Y := 10 * v
    let α₇ := α (Fin.last 6)
    let O := fun t => (y t - y (-t)) / 2
    let H := fun t => (F (-t) - F t) / 2
    let R := (0.15 * b ^ 2 + 6.5 * μ ^ 2) / 0.03857
    let x := fun t : ℝ => t ^ 2
    let F₀ := fun t => μ + 21 / 8 * (x t - 1 / 7) * b
    let A := fun t => selfWRSixA b Y (x t)
    let D := fun t => selfWRSixD b Y (x t)
    let U := fun t => selfWRU (x t)
    let m := b + 95 * μ
    let B₀ := fun t => selfWRFourB b Y (x t)
    let l := α₇ ^ 2
    let τ := R / (1 - 1.63 * l)
    let Q₀ := 1 + 7.90 * p ^ 2 + 27 * l
    let Hₑ := fun t => h₀ + h t
    let η := fun t => f t - F₀ t
    let e₀ := fun t => O t - α₇ * t
    let Z := 7 * (∫ t, t * H t ∂ν)
    let X₀ := fun t => H t - Z * t
    let Δ := fun t => H t - f t * O t - Hₑ t * H t
    let S := ∫ t, -D t * O t ^ 2 + 2 * α₇ * t * B₀ t * f t * O t +
      2 * r t * H t * (α₇ * t * U t * f t - A t * O t) ∂ν
    let V := ∫ t, (7.90 * p ^ 2 - 1.6 * x t) * H t ^ 2 ∂ν
    let E := ∫ t, e₀ t ^ 2 ∂ν
    let L := ∫ t, η t ^ 2 ∂ν
    let N := ∫ t, X₀ t ^ 2 ∂ν
    let P := ∫ t, t * m * Δ t ∂ν
    let I := ∫ t, h t ^ 2 ∂ν
    let Q := 18 * (μ + b / 2) ^ 2 - 7.5 * μ ^ 2 - 3.90 * b ^ 2
    let T := min (88 * v ^ 2) (70 * v ^ 2 - Q)
    l ≤ 0.10 → R ≤ 1 - 1.63 * l →
    2 * α₇ * P - 0.31 * l * R - l * T - 1.04 * Q₀ * I - 1.30 * Q₀ * h₀ ^ 2 -
      9.5 * L - (10 * τ + 3.6 * R) * E + V - 24.5 * N - (0.26 + 0.65 * l + 0.06) * Z ^ 2 ≤ S := by
  intro B a ν r X Ω F y M ε h b₀ h₀ f μ b v Y α₇ O H R x F₀ A D U m B₀ l τ Q₀ Hₑ η
    e₀ Z X₀ Δ S V E L N P I Q T hl hR
  obtain ⟨hh, hz⟩ := self_gp_trace hu hA
  obtain ⟨cH, he⟩ := self_wr_four_profiles hu hA
  obtain ⟨cf, co, ho, h₁, h₂⟩ := self_wr_four_centered hu hA
  have hQ : v - 0.2 * b = μ := by unfold v; ring
  have hY : 10 * v / 10 - 0.2 * b = μ := by unfold v; ring
  have hR' : selfWRSixR b (10 * v) ≤ 1 - 1.63 * l := by
    rw [selfWRSixR, hY]
    exact hR
  have hr := self_wr_four_bound a (e.norm_eq_one _) b v p α₇ h₀ hl cf co hh cH hR' he hz ho h₁ h₂
  dsimp only [selfWRSixR, selfWRSixF, selfWRFourMoment] at hr
  rw [hQ, hY] at hr
  exact hr

end HarmonicMap
