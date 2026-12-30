module

public import HarmonicMap.SixSphere.SelfLLCoeff
public import HarmonicMap.Defs.SelfLR
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap

/-!
# The low radial coefficients of a linear image

III.7B.3 of `main.tex`. The column maps commute with all three
low projections and with the remainder after these projections.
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

variable {E F : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
  [NormedAddCommGroup F] [InnerProductSpace ℝ F] [CompleteSpace F]

/-- Projection, tail and signed low numerator after applying a column map. -/
theorem self_nb_map (a : 𝔼) (ha : ‖a‖ = 1) {x : ℝ → E}
    (hx : ContinuousOn x (Icc (-1) 1)) (L : E →L[ℝ] F) :
    let ν := (μ).map (fun ξ : 𝕊 => (⟪(ξ : 𝔼), a⟫ : ℝ))
    let y := fun t => L (x t)
    (∀ j, selfLLCoeff ν y j = L (selfLLCoeff ν x j)) ∧
    (∀ t, selfLRTail ν y t = L (selfLRTail ν x t)) ∧
    ∀ q : ℝ, selfLLCoeff ν y 0 - q • selfLLCoeff ν y 2 =
      L (selfLLCoeff ν x 0 - q • selfLLCoeff ν x 2) := by
  intro ν y
  have hc (j : ℕ) : selfLLCoeff ν y j = L (selfLLCoeff ν x j) := by
    have hi : Integrable (fun t => selfZonal j t • x t) ν :=
      self_xo_integrable a ha ((self_zonal_continuous j).continuousOn.smul hx)
    unfold selfLLCoeff
    rw [← L.integral_comp_comm hi]
    simp only [map_smul, y]
  refine ⟨hc, fun t => ?_, fun q => ?_⟩
  · simp only [selfLRTail, selfLRPoly, hc, map_sub, map_add, map_smul, y]
  · rw [hc, hc, map_sub, map_smul]

end HarmonicMap
