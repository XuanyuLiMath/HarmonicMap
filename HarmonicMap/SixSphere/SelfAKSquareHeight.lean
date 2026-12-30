module

public import HarmonicMap.SixSphere.SelfAngularPoles
public import HarmonicMap.SixSphere.SelfGapRadius
import Mathlib.Tactic.Linarith

/-!
# Integrating the two shifted cubic estimates

III.5A.1 of `main.tex`. Multiply the angular comparison by the radius and keep the full
shifted square under the height measure.
-/

open MeasureTheory Metric Set
open scoped RealInnerProductSpace

public section

namespace HarmonicMap

local notation "𝔼" => EuclideanSpace ℝ (Fin 7)
local notation "𝕊" => sphere (0 : 𝔼) 1
local notation "μ" => sphereMeasure 𝔼

/-- Pass from the angular comparison at each height to the strong density.
The constant term is paired with the first radius moment. -/
theorem self_ak_square_height (a : 𝔼) (ha : ‖a‖ = 1)
    {F Q U D J E : ℝ → ℝ} {c : ℝ}
    (cQ : ContinuousOn Q (Icc (-1) 1)) (cU : ContinuousOn U (Icc (-1) 1))
    (cD : ContinuousOn D (Icc (-1) 1)) (cJ : ContinuousOn J (Icc (-1) 1))
    (cE : ContinuousOn E (Icc (-1) 1)) :
    let r := fun z : ℝ => Real.sqrt (1 - z ^ 2)
    let ρ := (μ).map (fun ξ : 𝕊 => (⟪(ξ : 𝔼), a⟫ : ℝ))
    let V := fun z => U z + D z + r z * (J z + E z)
    Integrable (fun z => U z + F z) ρ →
    (∀ z ∈ Icc (-1) 1, F z + r z * Q z ≤ r z * c + (D z + r z * (J z + E z))) →
    Integrable (fun z => r z * Q z) ρ ∧ Integrable V ρ ∧
    (∫ z, U z + F z ∂ρ) + (∫ z, r z * Q z ∂ρ) ≤ 75 * Real.pi / 256 * c + ∫ z, V z ∂ρ := by
  intro r ρ V iF h
  have cr : ContinuousOn r (Icc (-1) 1) :=
    (continuous_const.sub (continuous_id.pow 2)).sqrt.continuousOn
  have ir := self_pair_integrable a ha cr
  have iQ : Integrable (fun z => r z * Q z) ρ := self_pair_integrable a ha (cr.mul cQ)
  have iV : Integrable V ρ := self_pair_integrable a ha ((cU.add cD).add (cr.mul (cJ.add cE)))
  have ic : Integrable (fun z => r z * c) ρ := ir.mul_const c
  have hr : (∫ z, r z ∂ρ) = 75 * Real.pi / 256 := (self_gap_radius a ha).1
  refine ⟨iQ, iV, ?_⟩
  rw [← integral_add iF iQ, ← hr, ← integral_mul_const, ← integral_add ic iV]
  apply integral_mono_ae (iF.add iQ) (ic.add iV)
  filter_upwards [(self_angular_poles a ha).1] with z hz
  have h₀ := h z ⟨by nlinarith, by nlinarith⟩
  dsimp only [V, Pi.add_apply]
  linarith only [h₀]

end HarmonicMap
