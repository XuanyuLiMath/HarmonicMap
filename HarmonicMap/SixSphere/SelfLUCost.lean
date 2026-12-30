module

public import HarmonicMap.Defs.SelfLU
public import HarmonicMap.SixSphere.SelfXOIntegrable
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap

/-!
# Two pieces of the inverse charge

III.6B.3 of `main.tex`. Separate each constant correction
from its integrated angular square. The tangential charge
uses the sum of all six squared norms.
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

/-- The three charges integrate separately in the signed height measure. -/
theorem self_lu_cost (a : 𝔼) (ha : ‖a‖ = 1) {f : ℝ → 𝓢}
    (hf : ContinuousOn f (Icc (-1) 1)) (y z : ℝ) :
    let ν := (μ).map (fun ξ : 𝕊 => (⟪(ξ : 𝔼), a⟫ : ℝ))
    Integrable (fun t => selfLUCost y z (f t)) ν ∧
      (∫ t, selfLUCost y z (f t) ∂ν) = y * (∫ t, ‖(f t).1‖ ^ 2 ∂ν) +
        z * (∫ t, ‖(f t).2.1‖ ^ 2 ∂ν) + z * ∑ i, ∫ t, ‖(f t).2.2 i‖ ^ 2 ∂ν := by
  intro ν
  have h₁ : Integrable (fun t => y * ‖(f t).1‖ ^ 2) ν :=
    (self_pair_integrable a ha (hf.fst.norm.pow 2)).const_mul y
  have h₂ : Integrable (fun t => z * ‖(f t).2.1‖ ^ 2) ν :=
    (self_pair_integrable a ha (hf.snd.fst.norm.pow 2)).const_mul z
  have hi (i : Fin 6) : Integrable (fun t => ‖(f t).2.2 i‖ ^ 2) ν :=
    self_pair_integrable a ha ((continuousOn_pi.mp hf.snd.snd i).norm.pow 2)
  have h₃ : Integrable (fun t => ∑ i, ‖(f t).2.2 i‖ ^ 2) ν :=
    integrable_finsetSum _ fun i _ => hi i
  refine ⟨(h₁.add h₂).add (h₃.const_mul z), ?_⟩
  unfold selfLUCost
  rw [integral_add (h₁.fun_add h₂) (h₃.const_mul z), integral_add h₁ h₂,
    integral_const_mul, integral_const_mul, integral_const_mul,
    integral_finsetSum _ fun i _ => hi i]

end HarmonicMap
