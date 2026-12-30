module

public import HarmonicMap.SixSphere.SelfMJCharge
public import HarmonicMap.SixSphere.SelfMJTrace
public import HarmonicMap.SixSphere.SelfMJSym
public import HarmonicMap.SixSphere.SelfMJSkew
import Mathlib.Tactic.Abel

/-!
# The three radial estimates with their inverse charges

III.6B.4 and III.7C.1 of `main.tex`. The uniform weights are applied
after proving the three separate nonnegativity bounds in (ET2).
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

private theorem mj_reorder (a b c d e f : ℝ) : (a + b + c) + (d + e + f) =
    (a + d) + (b + e) + (c + f) := by abel

/-- The three estimates combine with the prices from (EV1) and (EV7). -/
theorem self_mj_total (a : 𝔼) (ha : ‖a‖ = 1) (p l R β u g δ c C H : ℝ)
    (h : ℝ → ℝ) (S N : ℝ → 𝕄) (h' : ℝ → ℝ) (S' N' : ℝ → 𝕄)
    (hp : 0 ≤ p) (hp' : p ≤ 1)
    (hh : ContinuousOn h (Icc (-1) 1)) (hh' : ContinuousOn h' (Icc (-1) 1))
    (hs : ContinuousOn S (Icc (-1) 1)) (hn : ContinuousOn N (Icc (-1) 1))
    (hs' : ContinuousOn S' (Icc (-1) 1)) (hn' : ContinuousOn N' (Icc (-1) 1)) :
    let ρ := (μ).map (fun ξ : 𝕊 => (⟪(ξ : 𝔼), a⟫ : ℝ))
    let r := fun t : ℝ => Real.sqrt (1 - t ^ 2)
    let ν := g / (4 * C)
    let ξ := g / (4 * selfLQY p g δ c)
    let ζ := g / (4 * selfLQZ p g δ c)
    0 ≤ ν → 0 ≤ ξ → ξ ≤ ζ →
    0.87 ≤ 1 - 8.30 * (1.5 * ν + 0.40 * ξ) →
    0.885 ≤ 1 - 8.30 * (0.60 * ν + 0.98 * ξ + 0.63 * ζ) →
    0.90 ≤ 1 - 8.30 * (0.15 * ν + (6 / 7) * ζ) →
    0 ≤ selfMGEnergy ρ h h' →
    0 ≤ selfMGEnergy ρ (fun t => ‖S t‖) (fun t => ‖S' t‖) →
    0 ≤ selfMGEnergy ρ (fun t => ‖N t‖) (fun t => ‖N' t‖) →
    (∀ x ∈ Icc (0 : ℝ) 1, H ≤ selfMIH (p ^ 2) R ν ξ x) →
      selfMJRemainder ρ p l R β u g δ c C H h S N h' S' N' +
        (ν * selfMJMean ρ h S N h' S' N' + selfMDCharge ρ 2 p g δ c h S N h' S' N') ≤
      (∫ t, selfMJEntry t (h t) (h' t) (selfETTrace p l R (r t) - u) ∂ρ) +
        (∫ t, selfMJEntry t ‖S t‖ ‖S' t‖ (selfETSym p β (r t) - u) ∂ρ) +
        (∫ t, selfMJEntry t ‖N t‖ ‖N' t‖ (selfETSkew p (r t) - u) ∂ρ) := by
  intro ρ r ν ξ ζ hν hξ hζ he hf hk eh es en hH
  have h₁ := self_mj_trace a ha hh hh' hp hp' l R u g (selfLQMuY p g δ c) H hH he eh
  have h₂ := self_mj_sym a ha hs.norm hs'.norm hp hν hξ hζ β u g
    (selfLQMuY p g δ c) (selfLQMuZ p g δ c) hf es
  have h₃ := self_mj_skew a ha hn.norm hn'.norm hp hp' hν (hξ.trans hζ) u g
    (selfLQMuN p g δ c) hk en
  have eq := self_mj_charge ρ p g δ c C h S N h' S' N'
  rw [eq]
  refine le_trans (le_of_eq ?_) (add_le_add (add_le_add h₁ h₂) h₃)
  exact mj_reorder _ _ _ _ _ _

end HarmonicMap
