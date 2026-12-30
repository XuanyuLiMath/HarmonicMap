module

public import HarmonicMap.Defs.SelfMHBalance
import Mathlib.Tactic.NormNum

/-!
# The fixed comparison on the given frame

III.7A.1 of `main.tex`. The joint upper bound from (FR4) permits
the two fixed costs. Use the three fractions of III.7B.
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

/-- Specialize the two weights, two costs, and three fractions of (6B.6). -/
theorem self_mh_balance
    {u : 𝔼 → 𝔼} {e f : OrthonormalBasis (Fin 7) ℝ 𝔼} {α x : Fin 7 → ℝ}
    (h : selfMFBalance u e f α x)
    (hb :
      let M₀ := 75 * Real.pi / 256
      let ρ₀ := (∑ i : Fin 6, α i.castSucc) / 6
      let S₀ := (Real.sqrt 6 / (7 * M₀)) • diagonal (fun i : Fin 6 => α i.castSucc - ρ₀)
      let p := 52 * ‖S₀‖ / 6.85
      let a := e (Fin.last 6)
      let b₀ := (14 : ℝ) • (∫ ξ, (⟪(ξ : 𝔼), a⟫ ^ 2 - 1 / 7) • u ξ ∂μ)
      selfMHBounds f b₀ (sphereAverage u) p (α (Fin.last 6) ^ 2)) :
    selfMHBalance u e f α x := by
  unfold selfMHBalance
  intro M₀ ρ₀ S₀ p a b₀ π₀ b v g β y₀ R l δ j hB d₀ δ₁ a₀ s₀ ℓ w m c γ t C M D Ps C₁ C₀
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, -, hC, hC₀, -, -, hcost⟩ := hb
  exact h 1.5 2 C₁ C₀ 0.16 0 0 (by norm_num) (by norm_num) hC hC₀ hcost

end HarmonicMap
