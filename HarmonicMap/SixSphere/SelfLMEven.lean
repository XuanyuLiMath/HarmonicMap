module

public import HarmonicMap.SixSphere.SelfLMLink
public import HarmonicMap.Defs.SelfLMBalance
import Mathlib.Tactic.Linarith

/-!
# The even comparison with explicit radial blocks

III.6B.2 of `main.tex`. The nonlinear mean term and both
linear sources stay unchanged. Only the part quadratic in
the second angular mode is replaced.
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

private theorem lm_extend {X Y Z W : ℝ} (h : X ≤ Y + Z - W) (M A B C D : ℝ) :
    M + X + A + B + C + D ≤ M - W + Y + Z + A + B + C + D := by
  have hh : M + X ≤ M - W + Y + Z := by linarith only [h]
  exact add_le_add (add_le_add (add_le_add (add_le_add hh le_rfl) le_rfl) le_rfl) le_rfl

/-- Replace the three quadratic columns in the even comparison by the form of (EV5). -/
theorem self_lm_even {u : 𝔼 → 𝔼} (hu : IsSmoothLink 6 6 u)
    (e f : OrthonormalBasis (Fin 7) ℝ 𝔼) (α : Fin 7 → ℝ)
    (l Rm δ hB δ₀ c τ w C C₀ : ℝ) (hδ : 0 ≤ δ₀) (hτ : 0 < τ) (hc : τ < 6.1136) :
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
    0 < selfLKW (selfLLLY p g τ) (6.1136 - τ) →
    0 < selfLKW (selfLLLA p g τ) (6.1136 - τ) →
    selfLMEven u e f α l Rm δ hB δ₀ c τ w C C₀ ≤
      selfLJEven u e f α l Rm δ hB δ₀ c τ w C C₀ := by
  intro a M₀ m S₀ p π₀ m₁ b v g hy hz
  exact lm_extend (self_lm_link hu e f α δ₀ c τ hδ hτ hc hy hz) _ _ _ _ _

end HarmonicMap
