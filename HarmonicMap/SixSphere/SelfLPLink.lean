module

public import HarmonicMap.SixSphere.SelfLPTable
public import HarmonicMap.SixSphere.SelfECProfile
import HarmonicMap.Sphere.CurrentOperator
import Mathlib.Tactic.Positivity

/-!
# The smaller angular forms for the smooth link

III.7B.1 of `main.tex`. The quadratic projection of the
even part is continuous at the poles. This suffices for the
comparison between (FI1) and (EV5).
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

/-- The quadratic profile of the smooth link satisfies the full comparison of (FI1). -/
theorem self_lp_link {u : 𝔼 → 𝔼} (hu : IsSmoothLink 6 6 u)
    (e f : OrthonormalBasis (Fin 7) ℝ 𝔼) (α : Fin 7 → ℝ)
    (δ₀ c : ℝ) (hδ : 0 ≤ δ₀) (hδ' : δ₀ ≤ 0.30) :
    let ι := fun y : 𝔽 => ∑ i : Fin 6, (y i : ℝ) • e i.castSucc
    let a := e (Fin.last 6)
    let M₀ := 75 * Real.pi / 256
    let m := (∑ i : Fin 6, α i.castSucc) / 6
    let S₀ := (Real.sqrt 6 / (7 * M₀)) • diagonal (fun i : Fin 6 => α i.castSucc - m)
    let p := 52 * ‖S₀‖ / 6.85
    let ρ := (μ).map (fun ξ : 𝕊 => (⟪(ξ : 𝔼), a⟫ : ℝ))
    let r := fun t : ℝ => Real.sqrt (1 - t ^ 2)
    let π₀ := fun w : 𝔼 => WithLp.toLp 2 (fun i : Fin 6 => (⟪w, f i.castSucc⟫ : ℝ))
    let m₁ := π₀ (sphereAverage u)
    let b := π₀ ((14 : ℝ) • (∫ ξ, (⟪(ξ : 𝔼), a⟫ ^ 2 - 1 / 7) • u ξ ∂μ))
    let v := m₁ + (0.2 : ℝ) • b
    let q := fun z (w : 𝔽) => WithLp.toLp 2 (fun i : Fin 6 =>
      (⟪u (ι (r z • w) + z • a), f i.castSucc⟫ : ℝ)) - w
    let G := fun z w => (1 / 2 : ℝ) • (q z w + (1 : ℝ) • q (-z) w)
    let B := fun z k => harmonicProj 5 2 (fun η : 𝕋 => G z η k)
    let g := 20 * ‖b‖ ^ 2 + 280 * ‖v‖ ^ 2
    p ≤ 1 → g ≤ 8.6 → selfLPBound ρ p g δ₀ c B ≤ selfLMBound ρ p g δ₀ c 0.8 B := by
  intro ι a M₀ m S₀ p ρ r π₀ m₁ b v q G B g hp' hg'
  have hb := (self_ec_profile hu e f 1 2).1
  have hp : 0 ≤ p := by unfold p; positivity
  have hg : 0 ≤ g := by unfold g; positivity
  exact self_lp_table a (e.norm_eq_one _) hb (fun _ _ => harmonicProj_mem _ _ _)
    c hp hp' hg hg' hδ hδ'

end HarmonicMap
