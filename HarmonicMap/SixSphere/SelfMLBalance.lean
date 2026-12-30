module

public import HarmonicMap.SixSphere.SelfMLBounds
public import HarmonicMap.SixSphere.SelfMIWeak
import Mathlib.Tactic.Linarith

/-!
# Fixing the trace lower bound on the link

III.7C.2–3 of `main.tex`. The weak charge and the
two fixed rows hold on the frame from the preceding comparison.
-/

open MeasureTheory Metric Set Matrix
open scoped ContDiff RealInnerProductSpace Matrix.Norms.Frobenius

public section

namespace HarmonicMap

local notation "𝔼" => EuclideanSpace ℝ (Fin 7)
local notation "𝔽" => EuclideanSpace ℝ (Fin 6)
local notation "𝕊" => sphere (0 : 𝔼) 1
local notation "𝕋" => sphere (0 : 𝔽) 1
local notation "μ" => sphereMeasure 𝔼
local notation "σ" => sphereMeasure 𝔽
local notation "𝓛" => Lp ℝ 2 σ
local notation "𝓑" => (Fin 6 → 𝓛)
local notation "𝓢" => (𝓛 × 𝓛 × 𝓑)
local notation "𝕄" => Matrix (Fin 6) (Fin 6) ℝ

/-- Specialize the trace parameter without changing any angular coefficients. -/
theorem self_ml_balance
    {u : 𝔼 → 𝔼} {e f : OrthonormalBasis (Fin 7) ℝ 𝔼} {α x : Fin 7 → ℝ}
    (h : selfMJBalance u e f α x)
    (hb :
      let M₀ := 75 * Real.pi / 256
      let ρ₀ := (∑ i : Fin 6, α i.castSucc) / 6
      let S₀ := (Real.sqrt 6 / (7 * M₀)) • diagonal (fun i : Fin 6 => α i.castSucc - ρ₀)
      let p := 52 * ‖S₀‖ / 6.85
      let a := e (Fin.last 6)
      let b₀ := (14 : ℝ) • (∫ ξ, (⟪(ξ : 𝔼), a⟫ ^ 2 - 1 / 7) • u ξ ∂μ)
      selfMHBounds f b₀ (sphereAverage u) p (α (Fin.last 6) ^ 2))
    (hw :
       let M₀ := 75 * Real.pi / 256
       let ρ₀ := (∑ i : Fin 6, α i.castSucc) / 6
       let S₀ := (Real.sqrt 6 / (7 * M₀)) • diagonal (fun i : Fin 6 => α i.castSucc - ρ₀)
       let p := 52 * ‖S₀‖ / 6.85
       let a := e (Fin.last 6)
       let b₀ := (14 : ℝ) • (∫ ξ, (⟪(ξ : 𝔼), a⟫ ^ 2 - 1 / 7) • u ξ ∂μ)
       let π₀ : 𝔼 → 𝔽 := fun ξ => WithLp.toLp 2 (fun i : Fin 6 => (⟪ξ, f i.castSucc⟫ : ℝ))
       let b := π₀ b₀
       let v := π₀ (sphereAverage u) + (0.2 : ℝ) • b
       let g := 20 * ‖b‖ ^ 2 + 280 * ‖v‖ ^ 2
       let β := (⟪b₀, f (Fin.last 6)⟫ : ℝ)
       let y₀ := (⟪sphereAverage u, f (Fin.last 6)⟫ : ℝ)
       let R := (0.15 * β ^ 2 + 6.5 * y₀ ^ 2) / 0.03857
       let l := α (Fin.last 6) ^ 2
       let m := Real.sqrt (spread x - (1 - x (Fin.last 6)) ^ 2 / 6)
       selfMIParameters p l R g m) :
    selfMLBalance u e f α x := by
  unfold selfMLBalance
  intro M₀ ρ₀ S₀ p a b₀ π₀ b v g β y₀ R l δ j hB d₀ δ₁ a₀ s₀ ℓ w m c γ t C M D Ps C₁ C₀ H B
  obtain ⟨-, -, -, -, -, -, -, -, hT, -, hr, -⟩ := hb
  change 0 < 1 - 1.63 * l - R at hr
  have hl : 0 ≤ l := sq_nonneg _
  have hr' : R ≤ 1 := by linarith only [hr, hl]
  have hc : selfMLBounds p l R g m hB :=
    self_ml_bounds hw hr' hT ((min_le_left _ _).trans (min_le_left _ _)) (min_le_right _ _)
  obtain ⟨hp, hp', -⟩ := hw
  exact ⟨hc, self_mi_weak (α (Fin.last 6)) β y₀ hp hp'.le, h H hc.2.1⟩

end HarmonicMap
