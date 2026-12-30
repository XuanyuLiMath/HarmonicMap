module

public import HarmonicMap.Defs.SelfLR
public import HarmonicMap.SixSphere.SelfLLCoeff
public import HarmonicMap.SixSphere.SelfPairIntegral
public import HarmonicMap.SixSphere.SelfZonalBasic

/-!
# Testing a degree-four radial polynomial

III.6B.3 of `main.tex`. Only the three even zonal coefficients
contribute to the pairing with the minimizing polynomial.
-/

open MeasureTheory Metric Set
open scoped RealInnerProductSpace

public section

namespace HarmonicMap

local notation "𝔼" => EuclideanSpace ℝ (Fin 7)
local notation "𝕊" => sphere (0 : 𝔼) 1
local notation "μ" => sphereMeasure 𝔼

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]

/-- Pair the three retained modes with an arbitrary continuous Hilbert space profile. -/
theorem self_lr_poly (a : 𝔼) (ha : ‖a‖ = 1) {f : ℝ → E}
    (hf : ContinuousOn f (Icc (-1) 1)) (x y z : E) :
    let ν := (μ).map (fun ξ : 𝕊 => (⟪(ξ : 𝔼), a⟫ : ℝ))
    (∫ t, ⟪f t, selfLRPoly x y z t⟫ ∂ν) =
      ⟪selfLLCoeff ν f 0, x⟫ + ⟪selfLLCoeff ν f 2, y⟫ + ⟪selfLLCoeff ν f 4, z⟫ := by
  intro ν
  have hi (i : ℕ) (w : E) :
      Integrable (fun t => selfZonal i t * ⟪f t, w⟫) ν :=
    self_pair_integrable a ha ((self_zonal_continuous i).continuousOn.mul
      (hf.inner (𝕜 := ℝ) continuousOn_const))
  have h (i : ℕ) (w : E) :
      ⟪selfLLCoeff ν f i, w⟫ = ∫ t, selfZonal i t * ⟪f t, w⟫ ∂ν :=
    self_ll_coeff a ha hf w i
  have hz (t : ℝ) : selfZonal 0 t = 1 := by rw [selfZonal]
  have e : (fun t => ⟪f t, selfLRPoly x y z t⟫) = fun t =>
      selfZonal 0 t * ⟪f t, x⟫ + selfZonal 2 t * ⟪f t, y⟫ + selfZonal 4 t * ⟪f t, z⟫ := by
    funext t
    rw [selfLRPoly, inner_add_right, inner_add_right, real_inner_smul_right,
      real_inner_smul_right, hz, one_mul]
  have hi' : Integrable (fun t => selfZonal 0 t * ⟪f t, x⟫ +
      selfZonal 2 t * ⟪f t, y⟫) ν := (hi 0 x).add (hi 2 y)
  rw [e, integral_add hi' (hi 4 z), integral_add (hi 0 x) (hi 2 y), h, h, h]

end HarmonicMap
