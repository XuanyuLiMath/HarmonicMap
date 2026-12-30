module

public import HarmonicMap.Defs.SelfWRDensity
public import HarmonicMap.SixSphere.SelfWRBessel
import HarmonicMap.SixSphere.SelfPairIntegral
import Mathlib.Tactic.FunProp

/-!
# Integrability of the weak radial expressions

III.4A.1, `main.tex` lines 13618–13643. Separate the single
round energy denominator from the continuous terms.
-/

open MeasureTheory Set
open scoped RealInnerProductSpace

public section

namespace HarmonicMap

local notation "𝔼" => EuclideanSpace ℝ (Fin 7)
local notation "𝕊" => Metric.sphere (0 : 𝔼) 1
local notation "μ" => sphereMeasure 𝔼

/-- Integrability on the signed height measure, including the two poles. -/
theorem self_wr_integrable (a : 𝔼) (ha : ‖a‖ = 1) {f D : ℝ → ℝ}
    (hf : ContinuousOn f (Icc (-1) 1)) (hD : ContinuousOn D (Icc (-1) 1)) (α : ℝ) :
    let ν := (μ).map (fun ξ : 𝕊 => (⟪(ξ : 𝔼), a⟫ : ℝ))
    Integrable (fun t => selfWRForm t (D t) (f t)) ν ∧
      Integrable (fun t => selfWRDensity α t (D t) (f t)) ν := by
  intro ν
  have h₁ : Integrable (fun t => (selfWRBc + 1.14 * (1 - t ^ 2)) * D t ^ 2) ν :=
    self_pair_integrable a ha (by fun_prop)
  have h₂ := (self_wr_energy_integrable a ha hD).const_mul selfWRSigma
  have h₃ : Integrable (fun t => selfWRPotential t * f t ^ 2) ν := by
    have h : Continuous selfWRPotential := by unfold selfWRPotential; fun_prop
    exact self_pair_integrable a ha (h.continuousOn.mul (hf.pow 2))
  have h₄ : Integrable (fun t =>
      2 * α * Real.sqrt (1 - t ^ 2) * t * selfWRU (t ^ 2) * f t) ν :=
    self_pair_integrable a ha (by unfold selfWRU; fun_prop)
  have hi := (h₁.add h₂).add h₃
  exact ⟨hi, hi.sub h₄⟩

end HarmonicMap
