module

public import HarmonicMap.SixSphere.SelfHBGap
public import HarmonicMap.Defs.SelfWRWeight
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.MeasureTheory.Function.L2Space
import Mathlib.Tactic.Abel
import Mathlib.Tactic.Ring

/-!
# The six coordinates in the meridional identity

III.5D.1 of `main.tex`. Use the Hilbert sum of the six
angular coefficient spaces in (2D.1).
-/

open MeasureTheory Metric Set
open scoped RealInnerProductSpace

public section

namespace HarmonicMap

local notation "𝔼" => EuclideanSpace ℝ (Fin 7)
local notation "𝕊" => sphere (0 : 𝔼) 1
local notation "μ" => sphereMeasure 𝔼
local notation "𝓛" => Lp ℝ 2 (sphereMeasure (EuclideanSpace ℝ (Fin 6)))
local notation "𝓑" => (Fin 6 → 𝓛)

/-- The two terms from the kinetic energy on an odd angular profile. -/
theorem self_hb_gap_modes (a : 𝔼) (ha : ‖a‖ = 1) {f D : ℝ → 𝓑}
    (hf : ContinuousOn f (Icc (-1) 1)) (hD : ContinuousOn D (Icc (-1) 1))
    (h₀ : f 0 = 0) (hd : ∀ t ∈ Ioo (-1 : ℝ) 1, HasDerivAt f ((1 - t ^ 2)⁻¹ • D t) t) :
    let ν := (μ).map (fun ξ : 𝕊 => (⟪(ξ : 𝔼), a⟫ : ℝ))
    let s := fun t : ℝ => 1 - t ^ 2
    let W := fun t => selfWRBc + 1.14 * s t
    let M := fun t => ∑ k, ‖f t k‖ ^ 2
    let L := fun t => D t - (1 / t) • f t
    let Q := fun t => W t * (∑ k, ‖D t k‖ ^ 2)
    let G := fun t => (5 * selfWRBc + 7 * 1.14 * s t) * M t
    let R := fun t => W t * (∑ k, ‖L t k‖ ^ 2)
    Integrable Q ν ∧ Integrable G ν ∧ Integrable R ν ∧
      (∫ t, Q t ∂ν) = (∫ t, G t ∂ν) + ∫ t, R t ∂ν := by
  let L := (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin 6 => 𝓛)).symm.toContinuousLinearMap
  have hz : (L ∘ f) 0 = 0 := by rw [Function.comp_apply, h₀, map_zero]
  have dx (t : ℝ) (ht : t ∈ Ioo (-1 : ℝ) 1) :
      HasDerivAt (L ∘ f) ((1 - t ^ 2)⁻¹ • (L ∘ D) t) t :=
    (L.hasFDerivAt.comp_hasDerivAt t (hd t ht)).congr_deriv (map_smul L _ _)
  have h := self_hb_gap a ha selfWRBc (L.continuous.comp_continuousOn hf)
    (L.continuous.comp_continuousOn hD) hz dx
  have hn (v : 𝓑) : ‖L v‖ ^ 2 = ∑ k, ‖v k‖ ^ 2 := PiLp.norm_sq_eq_of_L2 _ (L v)
  simpa only [Function.comp_apply, ← map_smul, ← map_sub, hn] using h

end HarmonicMap
