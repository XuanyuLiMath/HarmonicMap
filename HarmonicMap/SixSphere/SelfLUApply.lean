module

public import HarmonicMap.SixSphere.SelfLULinear
public import HarmonicMap.SixSphere.SelfXOIntegrable
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap

/-!
# Commuting the projection and the angular action

III.6B.3 of `main.tex`. Take each mean in the full
product of the angular spaces.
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

/-- Integration commutes with the two fixed actions on the columns. -/
theorem self_lu_apply (a : 𝔼) (ha : ‖a‖ = 1) (b v : 𝔽) {X Y : ℝ → 𝓧}
    (hx : ContinuousOn X (Icc (-1) 1)) (hy : ContinuousOn Y (Icc (-1) 1)) :
    let ν := (μ).map (fun ξ : 𝕊 => (⟪(ξ : 𝔼), a⟫ : ℝ))
    let f := fun t => selfLUAct b (X t) + selfLUAct v (Y t)
    ContinuousOn f (Icc (-1) 1) ∧
      (∫ t, f t ∂ν) = selfLUAct b (∫ t, X t ∂ν) + selfLUAct v (∫ t, Y t ∂ν) := by
  intro ν f
  obtain ⟨L, hl⟩ := self_lu_linear b
  obtain ⟨K, hk⟩ := self_lu_linear v
  have hL : ContinuousOn (fun t => L (X t)) (Icc (-1) 1) := L.continuous.comp_continuousOn hx
  have hK : ContinuousOn (fun t => K (Y t)) (Icc (-1) 1) := K.continuous.comp_continuousOn hy
  unfold f
  simp_rw [← hl, ← hk]
  refine ⟨hL.add hK, ?_⟩
  unfold ν
  rw [integral_add (self_xo_integrable a ha hL) (self_xo_integrable a ha hK)]
  exact congrArg₂ (· + ·) (L.integral_comp_comm (self_xo_integrable a ha hx))
    (K.integral_comp_comm (self_xo_integrable a ha hy))

end HarmonicMap
