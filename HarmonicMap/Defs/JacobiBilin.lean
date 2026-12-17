module

public import HarmonicMap.Defs.GradInner
public import HarmonicMap.Defs.Link

/-!
# The polarized Jacobi form

`main.tex` lines 287–289: `H(V, W)` and `Q(V, W)` are the polarizations of `H` and `Q`.
`shiftedJacobiBilin (hShift d) u V W` is `H(V, W)`, and `shiftedJacobiBilin 0 u V W` is `Q(V, W)`.
-/

open MeasureTheory
open scoped RealInnerProductSpace

@[expose] public section

namespace HarmonicMap

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasureSpace E] {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F]

/-- The polarized shifted Jacobi form `∫_{S^d} (⟨dV, dW⟩ + (h - |∇u|²) ⟨V, W⟩)` for the
normalized measure; its diagonal is `shiftedJacobiForm h u`. -/
noncomputable def shiftedJacobiBilin (h : ℝ) (u V W : E → F) : ℝ :=
  ∫ ξ, (gradInner (homExt V) (homExt W) ξ + (h - gradNormSq (homExt u) ξ) * ⟪V ξ, W ξ⟫)
    ∂(sphereMeasure E)

end HarmonicMap
