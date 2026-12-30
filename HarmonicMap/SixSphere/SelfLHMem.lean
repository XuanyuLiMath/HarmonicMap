module

public import HarmonicMap.Defs.SelfLH
public import HarmonicMap.SixSphere.SelfXOIntegrable
public import HarmonicMap.SixSphere.SelfZonalBasic
public import HarmonicMap.SixSphere.SelfAngularAffine
import Mathlib.Analysis.Convex.Integral
import Mathlib.Tactic.FunProp

/-!
# The angular subspace of the radial moments

III.6B.1 of `main.tex`. All radial projections in (EV3)
take values in the same finite-dimensional harmonic subspace.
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

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]

/-- Taking the two moments and subtracting the low modes preserves the angular subspace. -/
theorem self_lh_mem (V : Submodule ℝ E) [FiniteDimensional ℝ V]
    (a : 𝔼) (ha : ‖a‖ = 1) {F : ℝ → E} (hf : ContinuousOn F (Icc (-1) 1))
    (hm : ∀ t, F t ∈ V) :
    let ν := (μ).map (fun ξ : 𝕊 => (⟪(ξ : 𝔼), a⟫ : ℝ))
    (∀ t, selfLHRem ν F t ∈ V) ∧ selfLHQ ν F ∈ V := by
  intro ν
  let r := fun t : ℝ => Real.sqrt (1 - t ^ 2)
  have : IsProbabilityMeasure ν := (self_angular_zonal a ha).1
  have cr : Continuous r := by unfold r; fun_prop
  have cq := self_zonal_continuous 2
  have h (g : ℝ → E) (hg : ContinuousOn g (Icc (-1) 1)) (hV : ∀ t, g t ∈ V) :
      (∫ t, g t ∂ν) ∈ V :=
    V.convex.integral_mem V.isClosed_of_finiteDimensional (ae_of_all _ hV)
      (self_xo_integrable a ha hg)
  have h₁ := h (fun t => r t • F t) (by fun_prop) (fun t => V.smul_mem _ (hm t))
  have h₂ := h (fun t => (t ^ 2 - 1 / 7 : ℝ) • r t • F t) (by fun_prop)
    (fun t => V.smul_mem _ (V.smul_mem _ (hm t)))
  exact ⟨fun t => V.sub_mem (V.smul_mem _ (hm t)) (V.add_mem h₁ (V.smul_mem _ h₂)),
    h (fun t => (selfZonal 2 t * r t) • F t) (by fun_prop) (fun t => V.smul_mem _ (hm t))⟩

end HarmonicMap
