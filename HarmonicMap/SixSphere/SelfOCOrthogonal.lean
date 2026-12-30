module

public import HarmonicMap.SixSphere.SelfXOIntegrable
import HarmonicMap.SixSphere.SelfAngularPoles
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap

/-!
# Orthogonality to the first odd radial direction

III.5D.3 of `main.tex`. Away from the poles the radial factor cancels
the denominator in the normalized mode. The remaining integral depends
only on the first height moment of the strong average.
-/

open MeasureTheory Metric Set
open scoped RealInnerProductSpace

public section

namespace HarmonicMap

local notation "𝔼" => EuclideanSpace ℝ (Fin 7)
local notation "𝔽" => EuclideanSpace ℝ (Fin 6)
local notation "𝕊" => sphere (0 : 𝔼) 1
local notation "μ" => sphereMeasure 𝔼

/-- A linear image of the odd average pairs to zero with the radial projection. -/
theorem self_oc_orthogonal (a : 𝔼) (ha : ‖a‖ = 1)
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
    {F : ℝ → 𝔽} (hf : ContinuousOn F (Icc (-1) 1)) (M : 𝔽 →L[ℝ] E) (d : E) :
    let ν := (μ).map (fun ξ : 𝕊 => (⟪(ξ : 𝔼), a⟫ : ℝ))
    let r := fun t : ℝ => Real.sqrt (1 - t ^ 2)
    let W := fun t => 2 * t / r t
    (∫ t, t • F t ∂ν) = 0 →
    Integrable (fun t => r t * ⟪M (F t), W t • d⟫) ν ∧
      (∫ t, r t * ⟪M (F t), W t • d⟫ ∂ν) = 0 := by
  intro ν r W h
  let L : 𝔽 →L[ℝ] ℝ := (innerSL ℝ d).comp M
  have hi : Integrable (fun t => t • F t) ν :=
    self_xo_integrable a ha (continuousOn_id.smul hf)
  have he : (fun t => r t * ⟪M (F t), W t • d⟫) =ᵐ[ν] fun t => 2 * L (t • F t) := by
    filter_upwards [(self_angular_poles a ha).1] with t ht
    have hr : r t ≠ 0 := (Real.sqrt_pos.2 ht).ne'
    rw [real_inner_smul_right, map_smul, smul_eq_mul]
    change r t * (2 * t / r t * ⟪M (F t), d⟫) = 2 * (t * ⟪d, M (F t)⟫)
    rw [real_inner_comm d, ← mul_assoc, mul_comm (r t), div_mul_cancel₀ _ hr, mul_assoc]
  refine ⟨((L.integrable_comp hi).const_mul 2).congr he.symm, ?_⟩
  rw [integral_congr_ae he, integral_const_mul, L.integral_comp_comm hi, h, map_zero, mul_zero]

end HarmonicMap
