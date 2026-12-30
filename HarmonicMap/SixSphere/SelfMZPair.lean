module

public import HarmonicMap.Defs.SelfLR
public import HarmonicMap.SixSphere.SelfLLCoeff
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
import Mathlib.Tactic.Module

/-!
# The two directions in the fixed radial source

III.7B.2–3 of `main.tex`. The scalar coefficients in each direction
recover both the signed vector coefficients and the full tail.
-/

open MeasureTheory
open scoped RealInnerProductSpace

public section

namespace HarmonicMap

local notation "𝔼" => EuclideanSpace ℝ (Fin 7)
local notation "𝕊" => Metric.sphere (0 : 𝔼) 1
local notation "μ" => sphereMeasure 𝔼

/-- Zonal projection and removal of the low polynomial preserve the two-source expansion. -/
theorem self_mz_pair {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [CompleteSpace E] (a : 𝔼) (ha : ‖a‖ = 1) {f g : ℝ → ℝ}
    (hf : Continuous f) (hg : Continuous g) (b v : E) :
    let ν := (μ).map (fun ξ : 𝕊 => (⟪(ξ : 𝔼), a⟫ : ℝ))
    let F := fun t => f t • b + g t • v
    (∀ i, selfLLCoeff ν F i = selfLLCoeff ν f i • b + selfLLCoeff ν g i • v) ∧
      ∀ t, selfLRTail ν F t = selfLRTail ν f t • b + selfLRTail ν g t • v := by
  intro ν F
  have h (i : ℕ) : selfLLCoeff ν F i = selfLLCoeff ν f i • b + selfLLCoeff ν g i • v := by
    have hi : Integrable (fun t => (selfZonal i t * f t) • b) ν :=
      self_xo_integrable a ha (((self_zonal_continuous i).mul hf).continuousOn.smul
        continuousOn_const)
    have hj : Integrable (fun t => (selfZonal i t * g t) • v) ν :=
      self_xo_integrable a ha (((self_zonal_continuous i).mul hg).continuousOn.smul
        continuousOn_const)
    simp only [selfLLCoeff, F, smul_add, smul_smul, smul_eq_mul]
    rw [integral_add hi hj, integral_smul_const, integral_smul_const]
  refine ⟨h, fun t => ?_⟩
  simp only [selfLRTail, selfLRPoly, h, F, smul_eq_mul]
  module

end HarmonicMap
