module

public import HarmonicMap.SixSphere.SelfLUMean
public import HarmonicMap.Defs.SelfLU
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap

/-!
# Mean of an angular column

III.6B.3 of `main.tex`. The radial mean of the six
inputs preserves the symmetry and trace constraints.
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

local notation "𝓧" => (ℝ × 𝕄 × 𝕄 × 𝕄 × 𝕄 × 𝕄)

/-- Taking the constant radial mode preserves the matrix hypotheses of (6B.4). -/
theorem self_lu_shape (a : 𝔼) (ha : ‖a‖ = 1) {X : ℝ → 𝓧}
    (hx : ContinuousOn X (Icc (-1) 1)) (he : ∀ t, selfLUShape (X t)) :
    let ν := (μ).map (fun ξ : 𝕊 => (⟪(ξ : 𝔼), a⟫ : ℝ))
    selfLUShape (∫ t, X t ∂ν) := by
  intro ν
  obtain ⟨h₁, h₂, h₇⟩ := self_lu_mean a ha hx.snd.fst hx.snd.snd.snd.snd.fst
    (fun t => ⟨(he t).1, (he t).2.1, (he t).2.2.2.2.2.2.1⟩)
  obtain ⟨h₃, h₄, h₈⟩ := self_lu_mean a ha hx.snd.snd.fst hx.snd.snd.snd.snd.snd
    (fun t => ⟨(he t).2.2.1, (he t).2.2.2.1, (he t).2.2.2.2.2.2.2⟩)
  obtain ⟨h₅, h₆, -⟩ := self_lu_mean a ha hx.snd.snd.snd.fst hx.snd.snd.snd.snd.fst
    (fun t => ⟨(he t).2.2.2.2.1, (he t).2.2.2.2.2.1, (he t).2.2.2.2.2.2.1⟩)
  have heq : (∫ t, X t ∂ν) =
      ((∫ t, (X t).1 ∂ν),
        (∫ t, (X t).2.1 ∂ν),
        (∫ t, (X t).2.2.1 ∂ν),
        (∫ t, (X t).2.2.2.1 ∂ν),
        (∫ t, (X t).2.2.2.2.1 ∂ν),
        (∫ t, (X t).2.2.2.2.2 ∂ν)) := by
    rw [← integral_pair (self_xo_integrable a ha hx.snd.snd.snd.snd.fst)
      (self_xo_integrable a ha hx.snd.snd.snd.snd.snd),
      ← integral_pair (self_xo_integrable a ha hx.snd.snd.snd.fst)
        (self_xo_integrable a ha hx.snd.snd.snd.snd),
      ← integral_pair (self_xo_integrable a ha hx.snd.snd.fst)
        (self_xo_integrable a ha hx.snd.snd.snd),
      ← integral_pair (self_xo_integrable a ha hx.snd.fst)
        (self_xo_integrable a ha hx.snd.snd),
      ← integral_pair (self_xo_integrable a ha hx.fst)
        (self_xo_integrable a ha hx.snd)]
  rw [heq]
  exact ⟨h₁, h₂, h₃, h₄, h₅, h₆, h₇, h₈⟩

end HarmonicMap
