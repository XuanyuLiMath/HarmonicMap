module

public import HarmonicMap.Defs.Sphere
public import Mathlib.Analysis.InnerProductSpace.LinearMap
public import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap

/-!
# Mean and first spherical harmonic of a map on the sphere

`main.tex` line 343–344: for `u` on `S^d` (normalized measure),
`ū = ∫ u` (`sphereAverage`, the degree-0 part `Π₀ u`) and
`v = Π₁ u = A ξ` with `A = (d + 1) ∫ u ξᵀ` (`firstHarmonic`, a continuous linear map, so
`firstHarmonic u ξ = (dim E) ∫ ⟪ξ', ξ⟫ u ξ'`).
-/

open MeasureTheory

@[expose] public section

namespace HarmonicMap

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasureSpace E] {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F]

/-- The spherical mean `ū = ∫_{S^d} u` for the normalized measure. -/
noncomputable def sphereAverage (u : E → F) : F :=
  ∫ ξ, u ξ ∂(sphereMeasure E)

/-- The degree-1 projection `Π₁ u = A ξ`, `A = (dim E) ∫ u ξᵀ`, as a continuous linear map. -/
noncomputable def firstHarmonic (u : E → F) : E →L[ℝ] F :=
  (Module.finrank ℝ E : ℝ) • ∫ ξ, (innerSL ℝ (ξ : E)).smulRight (u ξ) ∂(sphereMeasure E)

end HarmonicMap
