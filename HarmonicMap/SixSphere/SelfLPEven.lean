module

public import HarmonicMap.SixSphere.SelfLPLink
public import HarmonicMap.Defs.SelfLPBalance

/-!
# Comparing the signed even energies

III.7B.1 of `main.tex`. The two angular sources are
unchanged when replacing (EV5) by (FI1).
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

private theorem lp_extend {X Y : ℝ} (h : X ≤ Y) (M A B C D : ℝ) :
    M + X + A + B + C + D ≤ M + Y + A + B + C + D :=
  add_le_add (add_le_add (add_le_add (add_le_add (add_le_add le_rfl h) le_rfl)
    le_rfl) le_rfl) le_rfl

/-- Keep the signed terms and use (FI1) on the quadratic part of the even comparison. -/
theorem self_lp_even {u : 𝔼 → 𝔼} (hu : IsSmoothLink 6 6 u)
    (e f : OrthonormalBasis (Fin 7) ℝ 𝔼) (α : Fin 7 → ℝ)
    (l Rm δ hB δ₀ c w C C₀ : ℝ) (hδ : 0 ≤ δ₀) (hδ' : δ₀ ≤ 0.30) :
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
    p ≤ 1 → g ≤ 8.6 → selfLPEven u e f α l Rm δ hB δ₀ c w C C₀ ≤
      selfLMEven u e f α l Rm δ hB δ₀ c 0.8 w C C₀ := by
  intro a M₀ m S₀ p π₀ m₁ b v g hp hg
  exact lp_extend (self_lp_link hu e f α δ₀ c hδ hδ' hp hg) _ _ _ _ _

end HarmonicMap
