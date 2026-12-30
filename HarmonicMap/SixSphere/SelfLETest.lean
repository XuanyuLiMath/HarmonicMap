module

public import HarmonicMap.SixSphere.SelfLEHigh

/-!
# Integration of the two-column inequality

III.6B.1 of `main.tex`. The two projection credits are subtracted
before the application of the matrix bound. Only the sum of the
two column actions enters the pairing.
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

/-- Integrate the projected pointwise bound and restore the full source. -/
theorem self_le_test (a : 𝔼) (ha : ‖a‖ = 1) {p q r s : ℝ → 𝔽} {Y : ℝ → 𝔽}
    {F G P : ℝ → ℝ} (c k : ℝ) (hy : ContinuousOn Y (Icc (-1) 1)) :
    let ν := (μ).map (fun ξ : 𝕊 => (⟪(ξ : 𝔼), a⟫ : ℝ))
    (Integrable G ν ∧ (∫ t, G t ∂ν) = (∫ t, F t ∂ν) - ∫ t, P t ∂ν) →
    (Integrable (fun t => ⟪p t, Y t⟫) ν ∧ Integrable (fun t => ⟪r t, Y t⟫) ν ∧
      (∫ t, ⟪r t, Y t⟫ ∂ν) = ∫ t, ⟪p t, Y t⟫ ∂ν) →
    (Integrable (fun t => ⟪q t, Y t⟫) ν ∧ Integrable (fun t => ⟪s t, Y t⟫) ν ∧
      (∫ t, ⟪s t, Y t⟫ ∂ν) = ∫ t, ⟪q t, Y t⟫ ∂ν) →
    (∀ t, k * G t ≤ c * ‖Y t‖ ^ 2 + ⟪r t + s t, Y t⟫) →
    k * ((∫ t, F t ∂ν) - (∫ t, P t ∂ν)) ≤
      c * (∫ t, ‖Y t‖ ^ 2 ∂ν) + ∫ t, ⟪p t + q t, Y t⟫ ∂ν := by
  intro ν h h₁ h₂ he
  obtain ⟨iG, hG⟩ := h
  obtain ⟨ip, ir, hpr⟩ := h₁
  obtain ⟨iq, is', hqs⟩ := h₂
  have iY : Integrable (fun t => ‖Y t‖ ^ 2) ν := self_pair_integrable a ha (hy.norm.pow 2)
  have h₀ := integral_mono (iG.const_mul k) ((iY.const_mul c).fun_add (ir.fun_add is'))
    (fun t => by simpa only [inner_add_left] using he t)
  rw [integral_const_mul, integral_add (iY.const_mul c) (ir.fun_add is'),
    integral_const_mul, integral_add ir is', hG, hpr, hqs] at h₀
  simp only [inner_add_left]
  rw [integral_add ip iq]
  exact h₀

end HarmonicMap
