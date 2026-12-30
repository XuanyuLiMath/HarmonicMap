module

public import HarmonicMap.SixSphere.SelfWRIntegral
public import HarmonicMap.Defs.SelfMYProfiles
import Mathlib.Tactic.Ring

/-!
# Radial tests for the low inverse

III.7B.2 of `main.tex`. All four integrals in a row are
polynomials in the radius and use the same moment functional.
-/

open MeasureTheory Metric Finset
open scoped RealInnerProductSpace

public section

namespace HarmonicMap

local notation "𝔼" => EuclideanSpace ℝ (Fin 7)
local notation "𝔽" => EuclideanSpace ℝ (Fin 6)
local notation "𝕊" => sphere (0 : 𝔼) 1
local notation "μ" => sphereMeasure 𝔼

/-- Integrate one radius polynomial using its finite coefficient list. -/
theorem self_my_integral (a : 𝔼) (ha : ‖a‖ = 1)
    (F : ℝ → ℝ) (n : ℕ) (c : ℕ → ℝ) (X : ℝ)
    (hf : ∀ r, F r = ∑ i ∈ range n, c i * r ^ i)
    (hx : (∑ i ∈ range n, c i * selfWRMoment (75 * Real.pi / 256) i) = X) :
    let ν := (μ).map (fun ξ : 𝕊 => (⟪(ξ : 𝔼), a⟫ : ℝ))
    (∫ t, F (Real.sqrt (1 - t ^ 2)) ∂ν) = X := by
  intro ν
  refine Eq.trans ?_ ((self_wr_polynomial_integral a ha n c).1.trans hx)
  exact integral_congr_ae (ae_of_all _ fun t => hf (Real.sqrt (1 - t ^ 2)))

end HarmonicMap
