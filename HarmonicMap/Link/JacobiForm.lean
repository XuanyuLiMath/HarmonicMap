module

public import HarmonicMap.Defs.Link

/-!
# Algebra of the shifted Jacobi form

`H = Q + h ‖W‖²`: the shift enters linearly (`main.tex` line 287).
-/

open MeasureTheory
open scoped ContDiff

@[expose] public section

namespace HarmonicMap

/-- `shiftedJacobiForm h u W = shiftedJacobiForm 0 u W + h ∫ ‖W‖²` for smooth `u`, `W`. -/
theorem shiftedJacobiForm_hShift_eq {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasureSpace E] {F : Type*} [NormedAddCommGroup F]
    [InnerProductSpace ℝ F] {U W : E → F} (h : ℝ)
    (hU : ContDiffOn ℝ ∞ (homExt U) ({0}ᶜ : Set E))
    (hW : ContDiffOn ℝ ∞ (homExt W) ({0}ᶜ : Set E)) :
    shiftedJacobiForm h U W = shiftedJacobiForm 0 U W + h * ∫ ξ, ‖W ξ‖ ^ 2 ∂(sphereMeasure E) := by
  sorry

end HarmonicMap
