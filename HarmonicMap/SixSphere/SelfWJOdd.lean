module

public import HarmonicMap.SixSphere.SelfWJEquator
import HarmonicMap.SixSphere.SelfAngularPoles
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Radial gap for the odd part of angular degree two

III.4E.1, `main.tex` lines 15148–15153. An odd height profile
coincides with its odd part throughout the support of the height law.
-/

open MeasureTheory Set
open scoped RealInnerProductSpace

public section

namespace HarmonicMap

local notation "𝔼" => EuclideanSpace ℝ (Fin 7)
local notation "𝕊" => Metric.sphere (0 : 𝔼) 1
local notation "μ" => sphereMeasure 𝔼

/-- The weak radial energy controls 36 times the mass of an odd height profile. -/
theorem self_wj_odd (a : 𝔼) (ha : ‖a‖ = 1) {f D : ℝ → ℝ}
    (hf : ContinuousOn f (Icc (-1) 1)) (hD : ContinuousOn D (Icc (-1) 1))
    (he : ∀ t ∈ Icc (-1) 1, f (-t) = -f t)
    (hd : ∀ t ∈ Ioo (-1) 1, HasDerivAt f (D t / (1 - t ^ 2)) t) :
    let ν := (μ).map (fun ξ : 𝕊 => (⟪(ξ : 𝔼), a⟫ : ℝ))
    36 * (∫ t, f t ^ 2 ∂ν) ≤ ∫ t, (selfWRBc + 1.14 * (1 - t ^ 2)) * D t ^ 2 +
      selfWRSigma * (D t ^ 2 / (1 - t ^ 2)) ∂ν := by
  intro ν
  have ho : (∫ t, f t ^ 2 ∂ν) = ∫ t, ((f t - f (-t)) / 2) ^ 2 ∂ν := by
    refine integral_congr_ae ?_
    filter_upwards [(self_angular_poles a ha).1] with t ht
    have hi : t ∈ Icc (-1 : ℝ) 1 := ⟨by nlinarith only [ht], by nlinarith only [ht]⟩
    rw [he t hi]
    ring
  rw [ho]
  exact self_wj_equator a ha hf hD hd

end HarmonicMap
