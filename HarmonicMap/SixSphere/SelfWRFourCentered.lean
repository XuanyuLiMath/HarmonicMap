module

public import HarmonicMap.Defs.SelfWRSix
public import HarmonicMap.SixSphere.SelfWRMean
import HarmonicMap.SixSphere.SelfWRFiveResidual
import HarmonicMap.SixSphere.SelfWRProfiles
import HarmonicMap.SixSphere.SelfWRRegular
import Mathlib.Tactic.Ring

/-!
# The centered weak profiles in (WR4)

III.4B.4–6, `main.tex` lines 14309–14548. The matched frame gives
the linear coefficient of the odd profile and the constant and
quadratic coefficients of the even profile.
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

/-- Regularity of the weak averages and the three vanishing moments in (WR4). -/
theorem self_wr_four_centered {u : 𝔼 → 𝔼} (hu : IsSmoothLink 6 6 u)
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
    let _h := fun t => 1 - (F t + F (-t)) / 2 - ε / M
    let b₀ := (14 : ℝ) • (∫ ξ, (⟪(ξ : 𝔼), a⟫ ^ 2 - 1 / 7) • u ξ ∂μₛ)
    let _h₀ := ε / M
    let f := fun t => (y t + y (-t)) / 2
    let μ := ⟪sphereAverage u, g (Fin.last 6)⟫
    let b := ⟪b₀, g (Fin.last 6)⟫
    let v := μ + 0.2 * b
    let Y := 10 * v
    let O := fun t => (y t - y (-t)) / 2
    let η := fun t => f t - selfWRSixF b Y (t ^ 2)
    ContinuousOn f (Icc (-1) 1) ∧ ContinuousOn O (Icc (-1) 1) ∧
      (∫ t, t * (O t - α (Fin.last 6) * t) ∂ν) = 0 ∧ (∫ t, η t ∂ν) = 0 ∧
      (∫ t, (t ^ 2 - 1 / 7) * η t ∂ν) = 0 := by
  intro B a ν r X Ω F y M ε _h b₀ _h₀ f μ b v Y O η
  have ha : ‖a‖ = 1 := e.norm_eq_one _
  obtain ⟨hy, hD, hd⟩ := self_wr_regular hu e g
  obtain ⟨h₁, hm, hb⟩ := self_wr_mean hu hA hy
  obtain ⟨hf, -, -, -, -, -, -, -, ho⟩ := self_wr_profiles a ha hy hD hd (α (Fin.last 6)) h₁
  have hn : MapsTo (fun t : ℝ => -t) (Icc (-1) 1) (Icc (-1) 1) := by
    intro t ht
    exact ⟨neg_le_neg ht.2, neg_le.mp ht.1⟩
  have hyr : ContinuousOn (fun t => y (-t)) (Icc (-1) 1) := hy.comp continuousOn_id.neg hn
  refine ⟨hf, (hy.sub hyr).div_const 2, ho, ?_⟩
  change ContinuousOn f (Icc (-1) 1) at hf
  change (∫ t, f t ∂ν) = μ at hm
  change 14 * (∫ t, (t ^ 2 - 1 / 7) * f t ∂ν) = b at hb
  have he : η = fun t => f t - ((∫ z, f z ∂ν) +
      21 / 8 * (t ^ 2 - 1 / 7) * (14 * ∫ z, (z ^ 2 - 1 / 7) * f z ∂ν)) := by
    funext t
    rw [hm, hb]
    unfold η selfWRSixF Y v
    ring
  rw [he]
  exact (self_wr_five_residual a ha hf).2

end HarmonicMap
