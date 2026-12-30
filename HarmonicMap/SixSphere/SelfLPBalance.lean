module

public import HarmonicMap.SixSphere.SelfLPEven
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity

/-!
# The comparison with the rounded angular forms

III.7B.1 of `main.tex`. The spread bound gives the range
for δ. The lowering column has a positive coefficient W
over the whole parameter range used in (FI1).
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
local notation "𝕄" => Matrix (Fin 6) (Fin 6) ℝ

private theorem lp_range {p g : ℝ} (hp : 0 ≤ p) (hp' : p ≤ 1) (hg : g ≤ 8.6) :
    0.05 + 0.19 * p ^ 2 ≤ 0.30 ∧ 0 < selfLKW (selfLLLY p g 0.8) (6.1136 - 0.8) := by
  unfold selfLKW selfLLLY
  constructor
  · nlinarith only [hp, hp']
  · linarith only [hp', hg]

/-- Specialize τ and replace the three forms by (FI1), retaining the budget (6B.2). -/
theorem self_lp_balance {u : 𝔼 → 𝔼} (hu : IsSmoothLink 6 6 u)
    {e f : OrthonormalBasis (Fin 7) ℝ 𝔼} {α x : Fin 7 → ℝ}
    (hM : selfLMBalance u e f α x) :
    let a := e (Fin.last 6)
    let M₀ := 75 * Real.pi / 256
    let m := (∑ i : Fin 6, α i.castSucc) / 6
    let S₀ := (Real.sqrt 6 / (7 * M₀)) • diagonal (fun i : Fin 6 => α i.castSucc - m)
    let p := 52 * ‖S₀‖ / 6.85
    let π₀ := fun w : 𝔼 => WithLp.toLp 2 (fun i : Fin 6 => (⟪w, f i.castSucc⟫ : ℝ))
    let m₁ := π₀ (sphereAverage u)
    let b := π₀ ((14 : ℝ) • (∫ ξ, (⟪(ξ : 𝔼), a⟫ ^ 2 - 1 / 7) • u ξ ∂μ))
    let v := m₁ + (0.2 : ℝ) • b
    let g := 20 * ‖b‖ ^ 2 + 280 * ‖v‖ ^ 2
    p ≤ 1 → g ≤ 8.6 → selfLPBalance u e f α x := by
  intro a M₀ m S₀ p π₀ m₁ b v g hp hg
  obtain ⟨hd', hy⟩ := lp_range (show 0 ≤ p by unfold p; positivity) hp hg
  unfold selfLPBalance
  intro M₀' ρ₀ S₀' p' a' b₀ π₀' b' v' g' β y₀ R l δ j hB d₀ χ δ₁ a₀ d s₀ ℓ w m' c
    γ t C M D Ps ζ C₁ C₀ hw hc hc₀ hb
  have hd : 0 ≤ d₀ := by unfold d₀; positivity
  have h := self_lp_even hu e f α l R δ hB d₀ c ζ C₁ C₀ hd hd' hp hg
  exact le_trans (add_le_add (add_le_add h le_rfl) le_rfl)
    (hM 0.8 ζ C₁ C₀ (by norm_num) hw hc hc₀ hb (by norm_num) hy)

end HarmonicMap
