module

public import HarmonicMap.Defs.SelfLL
public import HarmonicMap.SixSphere.SelfXOIntegrable
public import HarmonicMap.SixSphere.SelfZonalBasic
import HarmonicMap.SixSphere.SelfAngularAffine
import Mathlib.Analysis.Convex.Integral

/-!
# Vector coefficients for the tangent forms

III.6B.2 of `main.tex`, (EV5). Radial coefficients commute with
scalar coordinates and preserve the finite-dimensional angular space.
-/

open MeasureTheory Set
open scoped RealInnerProductSpace

public section

namespace HarmonicMap

local notation "𝔼" => EuclideanSpace ℝ (Fin 7)
local notation "𝕊" => Metric.sphere (0 : 𝔼) 1
local notation "μ" => sphereMeasure 𝔼

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]

/-- Testing a vector coefficient gives the zonal coefficient of the scalar profile. -/
theorem self_ll_coeff (a : 𝔼) (ha : ‖a‖ = 1) {f : ℝ → E}
    (hf : ContinuousOn f (Icc (-1) 1)) (w : E) (j : ℕ) :
    let ν := (μ).map (fun ξ : 𝕊 => (⟪(ξ : 𝔼), a⟫ : ℝ))
    ⟪selfLLCoeff ν f j, w⟫ = selfZonalCoeff ν (fun t => ⟪f t, w⟫) j := by
  intro ν
  have hi : Integrable (fun t => selfZonal j t • f t) ν :=
    self_xo_integrable a ha ((self_zonal_continuous j).continuousOn.smul hf)
  unfold selfLLCoeff selfZonalCoeff
  rw [real_inner_comm, ← integral_inner hi]
  exact integral_congr_ae (ae_of_all _ fun t => by
    dsimp only
    rw [real_inner_smul_right, real_inner_comm])

/-- The radial integral of a harmonic profile remains in its angular subspace. -/
theorem self_ll_mem (V : Submodule ℝ E) [FiniteDimensional ℝ V]
    (a : 𝔼) (ha : ‖a‖ = 1) {f : ℝ → E} (hf : ContinuousOn f (Icc (-1) 1))
    (hm : ∀ t, f t ∈ V) (j : ℕ) :
    let ν := (μ).map (fun ξ : 𝕊 => (⟪(ξ : 𝔼), a⟫ : ℝ))
    selfLLCoeff ν f j ∈ V := by
  intro ν
  have : IsProbabilityMeasure ν := (self_angular_zonal a ha).1
  have hi : Integrable (fun t => selfZonal j t • f t) ν :=
    self_xo_integrable a ha ((self_zonal_continuous j).continuousOn.smul hf)
  exact V.convex.integral_mem V.isClosed_of_finiteDimensional
    (ae_of_all _ fun t => V.smul_mem _ (hm t)) hi

end HarmonicMap
