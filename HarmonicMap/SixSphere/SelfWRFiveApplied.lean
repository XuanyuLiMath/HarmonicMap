module

public import HarmonicMap.SixSphere.SelfWRFive
public import HarmonicMap.SixSphere.SelfGPTrace
import HarmonicMap.SixSphere.SelfWRRegular
import HarmonicMap.SixSphere.SelfWRMean
import Mathlib.Tactic.Linarith

/-!
# The weak even average of the smooth link

III.4B.1, (WR5) of `main.tex`. The low moments are the same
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

/-- (WR5) with the actual trace mean and weak budget of the singular frame. -/
theorem self_wr_five_applied {u : 𝔼 → 𝔼} (hu : IsSmoothLink 6 6 u)
    {e g : OrthonormalBasis (Fin 7) ℝ 𝔼} {α : Fin 7 → ℝ}
    (hA : ∀ i, firstHarmonic u (e i) = α i • g i) :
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
    let d : ℝ := 1.69
    let hy := 0.69 * b - 3.5 * v
    let K := 0.45 * b + 1.5 * v
    let A := fun t : ℝ => selfWRSixA b Y (t ^ 2)
    let D := fun t : ℝ => selfWRSixD b Y (t ^ 2)
    let W := fun t : ℝ => selfWRSixW (t ^ 2)
    let R := (0.15 * b ^ 2 + 6.5 * μ ^ 2) / 0.03857
    let η := fun t => f t - (μ + 21 / 8 * (t ^ 2 - 1 / 7) * b)
    0 ≤ h₀ → h₀ ≤ 0.021 → R ≤ 1 →
    0.405 * b ^ 2 + 39.8 * v ^ 2 + (18.57 - 2.17 * R) * (∫ t, η t ^ 2 ∂ν) -
      14 * R * (∫ t, (1 - t ^ 2) / W t * h t ^ 2 ∂ν) ≤
    -83.68 * μ ^ 2 + 84.9 / 14 * μ * b + 0.7015 * b ^ 2 + 28.9 * (∫ t, η t ^ 2 ∂ν) -
      75 * d * μ * hy + 37 * d / 14 * b * K - 6.25 * hy ^ 2 - 27 / 49 * K ^ 2 +
      2 * (∫ t, r t * A t * (1 - (h₀ + h t)) * f t ∂ν) - (∫ t, D t * f t ^ 2 ∂ν) := by
  intro B a ν r X Ω F y M ε h b₀ h₀ f μ b v Y d hy K A D W R η hh₀ hh₀' hR
  obtain ⟨hy', -, -⟩ := self_wr_regular hu e g
  obtain ⟨-, hm, hb⟩ := self_wr_mean hu hA hy'
  obtain ⟨hh, hz⟩ := self_gp_trace hu hA
  have hn : MapsTo (fun t : ℝ => -t) (Icc (-1) 1) (Icc (-1) 1) := by
    intro t ht
    exact ⟨neg_le_neg ht.2, neg_le.mp ht.1⟩
  have hyr : ContinuousOn (fun t => y (-t)) (Icc (-1) 1) :=
    hy'.comp continuousOn_id.neg hn
  have hf : ContinuousOn f (Icc (-1) 1) := (hy'.add hyr).div_const 2
  have ht := self_wr_five a (e.norm_eq_one _) hf hh hh₀ hh₀'
  change (∫ t, f t ∂ν) = μ at hm
  change 14 * (∫ t, (t ^ 2 - 1 / 7) * f t ∂ν) = b at hb
  dsimp only at ht
  unfold ν at hm hb
  rw [hm, hb] at ht
  exact ht hR hz

end HarmonicMap
