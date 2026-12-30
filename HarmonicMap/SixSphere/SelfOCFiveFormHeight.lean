module

public import HarmonicMap.Defs.SelfOCFive
public import HarmonicMap.SixSphere.SelfXOIntegrable
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap

/-!
# Removing the height component from the three rows of (OC5)

III.5E.2 of `main.tex`. For fixed coefficients the angular pairing is
a continuous linear functional of the odd mean. Its height moment
therefore vanishes whenever the height moment of that mean vanishes.
-/

open MeasureTheory Metric Set
open scoped RealInnerProductSpace

public section

namespace HarmonicMap

local notation "𝔼" => EuclideanSpace ℝ (Fin 7)
local notation "𝔽" => EuclideanSpace ℝ (Fin 6)
local notation "𝕊" => sphere (0 : 𝔼) 1
local notation "μ" => sphereMeasure 𝔼
local notation "𝕄" => Matrix (Fin 6) (Fin 6) ℝ

/-- Subtracting a height multiple from any row leaves the integrated pairing unchanged. -/
theorem self_oc_five_form_height (a : 𝔼) (ha : ‖a‖ = 1)
    {F : ℝ → 𝔽} (hf : ContinuousOn F (Icc (-1) 1)) (b : 𝔽) (S N : 𝕄) (H : ℝ) :
    let ν := (μ).map (fun ξ : 𝕊 => (⟪(ξ : 𝔼), a⟫ : ℝ))
    (∫ t, t • F t ∂ν) = 0 →
    (∫ t, t * selfOCFiveForm b (F t) S N H ∂ν) = 0 := by
  intro ν h
  let L : 𝔽 →L[ℝ] ℝ :=
    (Real.sqrt 6 / 6) • (innerSL ℝ b).comp (Matrix.toEuclideanLin S).toContinuousLinearMap +
    (-H / 6) • innerSL ℝ b +
    (Real.sqrt 6 / 6) • (innerSL ℝ b).comp (Matrix.toEuclideanLin N).toContinuousLinearMap
  have hi : Integrable (fun t => t • F t) ν := self_xo_integrable a ha (continuousOn_id.smul hf)
  have he : (fun t => t * selfOCFiveForm b (F t) S N H) = fun t => L (t • F t) := by
    funext t
    rw [map_smul, smul_eq_mul]
    rfl
  rw [he, L.integral_comp_comm hi, h, map_zero]

end HarmonicMap
