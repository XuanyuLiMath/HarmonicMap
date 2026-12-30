module

public import HarmonicMap.SixSphere.SelfLMFive
public import HarmonicMap.SixSphere.SelfECProfile
import HarmonicMap.Sphere.CurrentOperator
import Mathlib.Tactic.Positivity

/-!
# The three angular columns for a smooth link

III.6B.2 of `main.tex`. The profile and its weighted derivative
come from the same angular harmonic projection. The required
parity follows from the symmetrization of the link.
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

/-- Apply (EV5) to the quadratic mode occurring in the even energy. -/
theorem self_lm_link {u : 𝔼 → 𝔼} (hu : IsSmoothLink 6 6 u)
    (e f : OrthonormalBasis (Fin 7) ℝ 𝔼) (α : Fin 7 → ℝ)
    (δ₀ c τ : ℝ) (hδ : 0 ≤ δ₀) (hτ : 0 < τ) (hc : τ < 6.1136) :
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
    let d := fun z (w : 𝔽) => WithLp.toLp 2 (fun i : Fin 6 =>
      (⟪conformalField u a (ι (r z • w) + z • a), f i.castSucc⟫ : ℝ))
    let D := fun z w => (1 / 2 : ℝ) • (d z w - (1 : ℝ) • d (-z) w)
    let B := fun z k => harmonicProj 5 2 (fun η : 𝕋 => G z η k)
    let T := fun z k => harmonicProj 5 2 (fun η : 𝕋 => D z η k)
    let g := 20 * ‖b‖ ^ 2 + 280 * ‖v‖ ^ 2
    let F₂ := fun z => selfECForm p (r z) g δ₀ c (B z) (T z)
    0 < selfLKW (selfLLLY p g τ) (6.1136 - τ) →
    0 < selfLKW (selfLLLA p g τ) (6.1136 - τ) →
    selfLMBound ρ p g δ₀ c τ B ≤ (∫ t, F₂ t ∂ρ) + (∫ t, selfLCPure (B t) (T t) ∂ρ) -
      τ * selfLHCost ρ B T := by
  intro ι a M₀ m S₀ p ρ r π₀ m₁ b v q G d D B T g F₂ hy hz
  obtain ⟨hb, ht, hd⟩ := self_ec_profile hu e f 1 2
  have he (t : ℝ) (_ : t ∈ Icc (-1 : ℝ) 1) : B (-t) = B t := by
    have hg : G (-t) = G t := by
      funext w
      unfold G
      rw [neg_neg, one_smul, one_smul, add_comm (q (-t) w)]
    unfold B
    rw [hg]
  have hp : 0 ≤ p := by unfold p; positivity
  have hg : 0 ≤ g := by unfold g; positivity
  exact self_lm_five a (e.norm_eq_one _) hb ht (fun _ _ => harmonicProj_mem _ _ _)
    (fun _ _ => harmonicProj_mem _ _ _) he hd hp hg hδ hτ.le (sub_nonneg.mpr hc.le) hy hz

end HarmonicMap
