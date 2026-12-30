module

public import HarmonicMap.SixSphere.SelfMJIntegral
public import HarmonicMap.SixSphere.SelfMJTotal
import Mathlib.Tactic.Linarith

/-!
# The integrated angular comparison

III.6B.4 and III.7C.1 of `main.tex`. Expand the fixed shift before
subtracting either inverse charge. Both terms of the shift remain.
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

/-- The integrated comparison including the constant and linear shift terms. -/
theorem self_mj_combine (a : 𝔼) (ha : ‖a‖ = 1) (O D : ℝ → 𝕄) (S₀ : 𝕄)
    (h₀ p l R β u g δ c C H : ℝ) (hp : 0 ≤ p) (hp' : p ≤ 1) :
    let ρ := (μ).map (fun ξ : 𝕊 => (⟪(ξ : 𝔼), a⟫ : ℝ))
    let r := fun t : ℝ => Real.sqrt (1 - t ^ 2)
    let ν := g / (4 * C)
    let ξ := g / (4 * selfLQY p g δ c)
    let ζ := g / (4 * selfLQZ p g δ c)
    let h := fun t => h₀ - selfAKTrace (O t)
    let S := fun t => selfAKSym (O t) - S₀
    let N := fun t => selfAKSkew (O t)
    let h' := fun t => -selfAKTrace (D t)
    let S' := fun t => selfAKSym (D t)
    let N' := fun t => selfAKSkew (D t)
    ContinuousOn h (Icc (-1) 1) → ContinuousOn h' (Icc (-1) 1) →
    ContinuousOn S (Icc (-1) 1) → ContinuousOn N (Icc (-1) 1) →
    ContinuousOn S' (Icc (-1) 1) → ContinuousOn N' (Icc (-1) 1) →
    0 ≤ ν → 0 ≤ ξ → ξ ≤ ζ →
    0.87 ≤ 1 - 8.30 * (1.5 * ν + 0.40 * ξ) →
    0.885 ≤ 1 - 8.30 * (0.60 * ν + 0.98 * ξ + 0.63 * ζ) →
    0.90 ≤ 1 - 8.30 * (0.15 * ν + (6 / 7) * ζ) →
    0 ≤ selfMGEnergy ρ h h' →
    0 ≤ selfMGEnergy ρ (fun t => ‖S t‖) (fun t => ‖S' t‖) →
    0 ≤ selfMGEnergy ρ (fun t => ‖N t‖) (fun t => ‖N' t‖) →
    (∀ x ∈ Icc (0 : ℝ) 1, H ≤ selfMIH (p ^ 2) R ν ξ x) →
      selfMJRemainder ρ p l R β u g δ c C H h S N h' S' N' +
        (ν * selfMJMean ρ h S N h' S' N' + selfMDCharge ρ 2 p g δ c h S N h' S' N') +
        (∫ t, selfMJLinear h₀ u (h t) S₀ (S t) ∂ρ) - u * (h₀ ^ 2 + ‖S₀‖ ^ 2) ≤
      ∫ t, selfETForm (O t) (D t) S₀ h₀ p l R β u (r t) ∂ρ := by
  intro ρ r ν ξ ζ h S N h' S' N' hh hh' hs hn hs' hn'
    hν hξ hζ he hf hk eh es en hH
  have h₁ := self_mj_total a ha p l R β u g δ c C H h S N h' S' N'
    hp hp' hh hh' hs hn hs' hn' hν hξ hζ he hf hk eh es en hH
  have h₂ := self_mj_integral a ha O D S₀ h₀ p l R β u hh hh' hs hn hs' hn'
  exact (sub_le_sub (add_le_add h₁ le_rfl) le_rfl).trans_eq h₂.symm

end HarmonicMap
