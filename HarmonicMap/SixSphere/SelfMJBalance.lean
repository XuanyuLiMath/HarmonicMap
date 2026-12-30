module

public import HarmonicMap.SixSphere.SelfMJEven

/-!
# Uniform comparison with the trace parameter

III.6B.4 and III.7C.1 of `main.tex`. The constants for all
three rows are available on the frame of the previous comparison.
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

/-- The integrated estimate holds for every lower bound on the trace potential. -/
theorem self_mj_balance {u : 𝔼 → 𝔼} (hu : IsSmoothLink 6 6 u)
    {e f : OrthonormalBasis (Fin 7) ℝ 𝔼} {α x : Fin 7 → ℝ}
    (hA : ∀ i, firstHarmonic u (e i) = α i • f i)
    (h : selfMHBalance u e f α x)
    (hb :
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
    selfMJBalance u e f α x := by
  unfold selfMJBalance
  intro M₀ ρ₀ S₀ p a b₀ π₀ b v g β y₀ R l δ j hB d₀ δ₁ a₀ s₀ ℓ w m c γ t C M D Ps C₁ C₀ ν ξ H hH
  obtain ⟨-, hp, -, -, -, -, -, -, -, -, -, -, -, -, hν, hξ, hζ, -, -, -, he, hf, hk, -⟩ := hb
  have ht := self_mj_even hu e f α hA l R δ hB d₀ c C₁ C₀ H hp.le hν hξ hζ he hf hk hH
  exact (add_le_add (add_le_add ht le_rfl) le_rfl).trans h

end HarmonicMap
