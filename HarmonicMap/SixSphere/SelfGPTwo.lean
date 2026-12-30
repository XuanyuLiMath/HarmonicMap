module

public import HarmonicMap.SixSphere.SelfGPCost
public import HarmonicMap.SixSphere.SelfGPRadial
import HarmonicMap.SixSphere.SelfGPRatio
import HarmonicMap.SixSphere.SelfGPTrace
import HarmonicMap.SixSphere.SelfAngularMoments
import HarmonicMap.SixSphere.SelfWRMean
import HarmonicMap.SixSphere.SelfWRRegular
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity

/-!
# Weak average and signed fourth projection in the singular frame

III.4A.5–6, `main.tex` lines 13935–14104, (GP2). Use the actual
derivative, weak moments, mean trace and angular variance in a
single application of the radial and conformal estimates.
-/

open MeasureTheory Metric
open scoped RealInnerProductSpace

public section

namespace HarmonicMap

local notation "𝔼" => EuclideanSpace ℝ (Fin 7)
local notation "𝕊" => sphere (0 : 𝔼) 1
local notation "μ" => sphereMeasure 𝔼
local notation "𝔽" => EuclideanSpace ℝ (Fin 6)
local notation "𝕋" => sphere (0 : 𝔽) 1
local notation "σ" => sphereMeasure 𝔽

/-- (GP2) from the matched frame estimates, with the (FL4) input displayed. -/
theorem self_gp_two_with_charge (sharp : Bool) {u : 𝔼 → 𝔼} (hu : IsSmoothLink 6 6 u)
    (hharm : IsHarmonicMapOn (homExt u) (sphere 0 1))
    {e f : OrthonormalBasis (Fin 7) ℝ 𝔼} {α : Fin 7 → ℝ}
    (hA : ∀ i, firstHarmonic u (e i) = α i • f i)
    {m p : ℝ} (hp : 0 ≤ p) (hp' : p ≤ 1) (hm : (0.28064 - 0.0365 * p) * p ≤ m)
    (hm' : m < 1) :
    let B := fun y : 𝔽 => ∑ i : Fin 6, (y i : ℝ) • e i.castSucc
    let a := e (Fin.last 6)
    let ν := (μ).map (fun ξ : 𝕊 => (⟪(ξ : 𝔼), a⟫ : ℝ))
    let r := fun z : ℝ => Real.sqrt (1 - z ^ 2)
    let X := fun (z : ℝ) (η : 𝕋) => B (r z • (η : 𝔽)) + z • a
    let Ω := fun η : 𝔽 => ∑ i : Fin 6, (η i : ℝ) • f i.castSucc
    let F := fun t => ∫ η, ⟪u (X t η), Ω (η : 𝔽)⟫ ∂σ
    let Y := fun t => ∫ η, ⟪u (X t η), f (Fin.last 6)⟫ ∂σ
    let O := fun t => (Y t - Y (-t)) / 2
    let M := 75 * Real.pi / 256
    let ε := M - (∑ i : Fin 6, α i.castSucc) / 7
    let h := fun t => 1 - (F t + F (-t)) / 2 - ε / M
    let H := fun t => ε / M + h t
    let b := (14 : ℝ) • (∫ ξ, (⟪(ξ : 𝔼), a⟫ ^ 2 - 1 / 7) • u ξ ∂μ)
    let P : 𝔼 → 𝔽 := fun ξ => WithLp.toLp 2 (fun i : Fin 6 => (⟪ξ, f i.castSucc⟫ : ℝ))
    let q := selfWHCharge sharp ⟪sphereAverage u, f (Fin.last 6)⟫ ⟪b, f (Fin.last 6)⟫
    let V := 17 * ‖P (sphereAverage u) + (0.2 : ℝ) • P b‖ ^ 2 + q
    let l := α (Fin.last 6) ^ 2
    let G := ∫ ξ, ‖conformalField u a ξ‖ ^ 2 ∂μ
    let δJ : ℝ := 9 / 4
    let Λ := 5 - δJ * 0.68 / (1 + 0.10 / 4)
    let c := Λ ^ 2 / (1.1 * δJ)
    let N := ∫ t, (∫ η, (⟪u (X t η), f (Fin.last 6)⟫ - Y t) ^ 2 ∂σ) ∂ν
    let U := ∫ ξ, ⟪u ξ, f (Fin.last 6)⟫ ^ 2 ∂μ
    let Z := ∫ ξ, (⟪(ξ : 𝔼), a⟫ * ⟪u ξ, f (Fin.last 6)⟫) ^ 2 ∂μ
    let D := l * (c * G + 5 * U + 26.25 * Z)
    let μ₀ := ⟪sphereAverage u, f (Fin.last 6)⟫
    let b₀ := ⟪b, f (Fin.last 6)⟫
    let R := (0.15 * b₀ ^ 2 + 6.5 * μ₀ ^ 2) / 0.03857
    let S := (0.15 * ‖P b‖ ^ 2 + 6.5 * ‖P (sphereAverage u)‖ ^ 2) / 0.03857
    let w := P (sphereAverage u) + (0.2 : ℝ) • P b
    let g := 20 * ‖P b‖ ^ 2 + 280 * ‖w‖ ^ 2
    let s₀ := 12 * ‖P b‖ ^ 2 + 160 * ‖w‖ ^ 2
    let t := (g + (0.05 + 0.19 * p ^ 2) + 0.08 * (R + 10 * l)) / (1 - m)
    let α₇ := α (Fin.last 6)
    let e₀ := fun z => O z - α₇ * z
    let y := fun z => (Y z + Y (-z)) / 2
    let η := fun z => y z - (μ₀ + 21 / 8 * (z ^ 2 - 1 / 7) * b₀)
    let W := fun z => ∫ η, ⟪conformalField u a (X z η), f (Fin.last 6)⟫ ∂σ
    let d := (37 - 10 * p) * l
    let T := fun z => 50.2 + 13.5 * (1 - z ^ 2) - r z * (39.6812 - 9.8865 * z ^ 2) -
      3.075 * r z + 0.684 * (1 - p ^ 2) * r z
    let C := fun z => 20.3558 + 0.684 * (1 - p ^ 2) * r z - d +
      z ^ 2 * (42.7562 / (1 + r z) - 28.20 + 9.8865 * r z)
    let D₀ := (∫ z, selfWRDensity α₇ z (W z) (Y z) ∂ν) + (2 * selfWRSeven / 7 - 1.75) * l
    let D₁ := -D + 2 * α₇ * (∫ z, r z * z * selfWRU (z ^ 2) * H z * O z ∂ν)
    let T₀ := (∫ z, T z * h z ^ 2 ∂ν) + 2 * 9.8865 * (ε / M) * (∫ z, r z * z ^ 2 * h z ∂ν) -
      39.55 * ε ^ 2 / M
    l ≤ 0.10 → 0 ≤ ε → ε / M ≤ 0.021 →
    c * (1 / 7 + (linkEnergy u - 6) / 2 + 5 * l / 7) +
      12.5 * (1 - firstHarmonicMass u) + (5 / 7 + 1.25) * l <
        1.953 + 4.22 * l - 16.5 * ‖sphereAverage u‖ ^ 2 →
    (-83.68) * μ₀ ^ 2 + 84.9 / 14 * μ₀ * b₀ + 0.7015 * b₀ ^ 2 + 28.9 * (∫ z, η z ^ 2 ∂ν) -
      2.625 * N + (15 + 15.375 - 10 / (1 + 5.5 * S)) * (∫ z, e₀ z ^ 2 ∂ν) -
      40 * ε ^ 2 / M + (∫ z, C z * h z ^ 2 ∂ν) + l * (1.47 - 9.15 * l + 4.39 * ε - V) +
      l * (0.15 + 0.57 * l + 16.5 * ‖sphereAverage u‖ ^ 2) ≤
        D₀ + D₁ + T₀ + 6 * (t - s₀) * (∫ z, e₀ z ^ 2 ∂ν) := by
  intro B a ν r X Ω F Y O M ε h H b P q V l G δJ Λ c N U Z D
    μ₀ b₀ R S w g s₀ t α₇ e₀ y η W d T C D₀ D₁ T₀ hl he hε hF
  have ha : ‖a‖ = 1 := e.norm_eq_one _
  have hK : 273.35 ≤ 55 * c := by norm_num [c, Λ, δJ]
  have hR : 0 ≤ R := by unfold R; positivity
  have hS : 0 ≤ S := by unfold S; positivity
  have hg : 0 ≤ g := by unfold g; positivity
  have hs : S ≤ 1.03 * g := (self_gp_ratio (P b) (P (sphereAverage u))).2.1
  have hσ : s₀ ≤ 0.60 * g := (self_angular_moments (P b) (P (sphereAverage u))).1
  obtain ⟨hy, hD, hd⟩ := self_wr_regular hu e f
  obtain ⟨hy₀, hμ, hb⟩ := self_wr_mean hu hA hy
  obtain ⟨hh, hh₀⟩ := self_gp_trace hu hA
  have hY := self_gp_cost_with_charge sharp hu hharm hA hl hF
  have H₂ := self_gp_radial a ha hy hD hd hh hp hp' hm hm' hg hR hS hs hl hσ he hK
    V (‖sphereAverage u‖ ^ 2) N D hy₀ hh₀ hε hY
  rw [hμ, hb] at H₂
  exact H₂

/-- (GP2) from the matched frame estimates, with the (FL4) input displayed. -/
theorem self_gp_two {u : 𝔼 → 𝔼} (hu : IsSmoothLink 6 6 u)
    (hharm : IsHarmonicMapOn (homExt u) (sphere 0 1))
    {e f : OrthonormalBasis (Fin 7) ℝ 𝔼} {α : Fin 7 → ℝ}
    (hA : ∀ i, firstHarmonic u (e i) = α i • f i)
    {m p : ℝ} (hp : 0 ≤ p) (hp' : p ≤ 1) (hm : (0.28064 - 0.0365 * p) * p ≤ m)
    (hm' : m < 1) :
    let B := fun y : 𝔽 => ∑ i : Fin 6, (y i : ℝ) • e i.castSucc
    let a := e (Fin.last 6)
    let ν := (μ).map (fun ξ : 𝕊 => (⟪(ξ : 𝔼), a⟫ : ℝ))
    let r := fun z : ℝ => Real.sqrt (1 - z ^ 2)
    let X := fun (z : ℝ) (η : 𝕋) => B (r z • (η : 𝔽)) + z • a
    let Ω := fun η : 𝔽 => ∑ i : Fin 6, (η i : ℝ) • f i.castSucc
    let F := fun t => ∫ η, ⟪u (X t η), Ω (η : 𝔽)⟫ ∂σ
    let Y := fun t => ∫ η, ⟪u (X t η), f (Fin.last 6)⟫ ∂σ
    let O := fun t => (Y t - Y (-t)) / 2
    let M := 75 * Real.pi / 256
    let ε := M - (∑ i : Fin 6, α i.castSucc) / 7
    let h := fun t => 1 - (F t + F (-t)) / 2 - ε / M
    let H := fun t => ε / M + h t
    let b := (14 : ℝ) • (∫ ξ, (⟪(ξ : 𝔼), a⟫ ^ 2 - 1 / 7) • u ξ ∂μ)
    let P : 𝔼 → 𝔽 := fun ξ => WithLp.toLp 2 (fun i : Fin 6 => (⟪ξ, f i.castSucc⟫ : ℝ))
    let v := ⟪sphereAverage u, f (Fin.last 6)⟫ + ⟪b, f (Fin.last 6)⟫ / 5
    let V := 17 * ‖P (sphereAverage u) + (0.2 : ℝ) • P b‖ ^ 2 + 29 * v ^ 2
    let l := α (Fin.last 6) ^ 2
    let G := ∫ ξ, ‖conformalField u a ξ‖ ^ 2 ∂μ
    let δJ : ℝ := 9 / 4
    let Λ := 5 - δJ * 0.68 / (1 + 0.10 / 4)
    let c := Λ ^ 2 / (1.1 * δJ)
    let N := ∫ t, (∫ η, (⟪u (X t η), f (Fin.last 6)⟫ - Y t) ^ 2 ∂σ) ∂ν
    let U := ∫ ξ, ⟪u ξ, f (Fin.last 6)⟫ ^ 2 ∂μ
    let Z := ∫ ξ, (⟪(ξ : 𝔼), a⟫ * ⟪u ξ, f (Fin.last 6)⟫) ^ 2 ∂μ
    let D := l * (c * G + 5 * U + 26.25 * Z)
    let μ₀ := ⟪sphereAverage u, f (Fin.last 6)⟫
    let b₀ := ⟪b, f (Fin.last 6)⟫
    let R := (0.15 * b₀ ^ 2 + 6.5 * μ₀ ^ 2) / 0.03857
    let S := (0.15 * ‖P b‖ ^ 2 + 6.5 * ‖P (sphereAverage u)‖ ^ 2) / 0.03857
    let w := P (sphereAverage u) + (0.2 : ℝ) • P b
    let g := 20 * ‖P b‖ ^ 2 + 280 * ‖w‖ ^ 2
    let s₀ := 12 * ‖P b‖ ^ 2 + 160 * ‖w‖ ^ 2
    let t := (g + (0.05 + 0.19 * p ^ 2) + 0.08 * (R + 10 * l)) / (1 - m)
    let α₇ := α (Fin.last 6)
    let e₀ := fun z => O z - α₇ * z
    let y := fun z => (Y z + Y (-z)) / 2
    let η := fun z => y z - (μ₀ + 21 / 8 * (z ^ 2 - 1 / 7) * b₀)
    let W := fun z => ∫ η, ⟪conformalField u a (X z η), f (Fin.last 6)⟫ ∂σ
    let d := (37 - 10 * p) * l
    let T := fun z => 50.2 + 13.5 * (1 - z ^ 2) - r z * (39.6812 - 9.8865 * z ^ 2) -
      3.075 * r z + 0.684 * (1 - p ^ 2) * r z
    let C := fun z => 20.3558 + 0.684 * (1 - p ^ 2) * r z - d +
      z ^ 2 * (42.7562 / (1 + r z) - 28.20 + 9.8865 * r z)
    let D₀ := (∫ z, selfWRDensity α₇ z (W z) (Y z) ∂ν) + (2 * selfWRSeven / 7 - 1.75) * l
    let D₁ := -D + 2 * α₇ * (∫ z, r z * z * selfWRU (z ^ 2) * H z * O z ∂ν)
    let T₀ := (∫ z, T z * h z ^ 2 ∂ν) + 2 * 9.8865 * (ε / M) * (∫ z, r z * z ^ 2 * h z ∂ν) -
      39.55 * ε ^ 2 / M
    l ≤ 0.10 → 0 ≤ ε → ε / M ≤ 0.021 →
    c * (1 / 7 + (linkEnergy u - 6) / 2 + 5 * l / 7) +
      12.5 * (1 - firstHarmonicMass u) + (5 / 7 + 1.25) * l <
        1.953 + 4.22 * l - 16.5 * ‖sphereAverage u‖ ^ 2 →
    (-83.68) * μ₀ ^ 2 + 84.9 / 14 * μ₀ * b₀ + 0.7015 * b₀ ^ 2 + 28.9 * (∫ z, η z ^ 2 ∂ν) -
      2.625 * N + (15 + 15.375 - 10 / (1 + 5.5 * S)) * (∫ z, e₀ z ^ 2 ∂ν) -
      40 * ε ^ 2 / M + (∫ z, C z * h z ^ 2 ∂ν) + l * (1.47 - 9.15 * l + 4.39 * ε - V) +
      l * (0.15 + 0.57 * l + 16.5 * ‖sphereAverage u‖ ^ 2) ≤
        D₀ + D₁ + T₀ + 6 * (t - s₀) * (∫ z, e₀ z ^ 2 ∂ν) := by
  exact self_gp_two_with_charge false hu hharm hA hp hp' hm hm'

end HarmonicMap
