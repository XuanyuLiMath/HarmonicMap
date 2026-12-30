module

public import HarmonicMap.SixSphere.SelfZonalParseval
public import HarmonicMap.SixSphere.SelfZonalSecondMass
public import HarmonicMap.SixSphere.SelfZonalRow

/-!
# The second expansion of the radial derivative

III.2D.3, `main.tex` lines 11728–11776, (2D.5). Apply the second
difference-of-masses identity to the weighted derivative. The algebra
of the two neighboring coefficients gives the three entries of each
row. The index below is one less than the positive degree in the sum.
-/

open MeasureTheory Set
open scoped RealInnerProductSpace

public section

namespace HarmonicMap

local notation "𝔼" => EuclideanSpace ℝ (Fin 7)
local notation "𝕊" => Metric.sphere (0 : 𝔼) 1
local notation "μ" => sphereMeasure 𝔼

/-- The convergent row expansion (2D.5), with no parity restriction. -/
theorem self_zonal_second (a : 𝔼) (ha : ‖a‖ = 1) {f D : ℝ → ℝ}
    (hf : ContinuousOn f (Icc (-1) 1)) (hD : ContinuousOn D (Icc (-1) 1))
    (hd : ∀ t ∈ Ioo (-1) 1, HasDerivAt f (D t / (1 - t ^ 2)) t) :
    let ν := (μ).map (fun ξ : 𝕊 => (⟪(ξ : 𝔼), a⟫ : ℝ))
    let F := selfZonalCoeff ν f
    HasSum (fun j => selfZonalRow F (j + 1) ^ 2 / (((j : ℝ) + 1) * (j + 6)))
      (∫ t, (1 - t ^ 2) * D t ^ 2 ∂ν) := by
  intro ν F
  have hc : ContinuousOn (fun t => t * D t) (Icc (-1) 1) := continuousOn_id.mul hD
  have hr := self_zonal_row F (selfZonalCoeff ν D)
    (fun j => self_zonal_by_parts a ha hf hD hd j)
  have hs := self_zonal_second_mass (R := selfZonalRow F) (self_zonal_parseval a ha hD)
    (self_zonal_parseval a ha hc) (fun j => self_zonal_mul a ha hD j) hr
  rw [self_zonal_difference a ha hD] at hs
  exact hs

end HarmonicMap
