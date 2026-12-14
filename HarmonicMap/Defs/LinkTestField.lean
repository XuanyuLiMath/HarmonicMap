module

public import HarmonicMap.Defs.RoundHarmonics

/-!
# The paired test fields of `lem:pairs`

`main.tex` lines 361–369: for a target vector `b`, `K_b = b ūᵀ - ū bᵀ` and `W_b = P b - K_b u`,
where `P = I - u uᵀ` is the tangential projection at `u(ξ)` and `ū` is the spherical mean of `u`.
Pointwise, `W_b ξ = (b - ⟪u ξ, b⟫ u ξ) - (⟪ū, u ξ⟫ b - ⟪b, u ξ⟫ ū)`.
-/

open MeasureTheory
open scoped RealInnerProductSpace

@[expose] public section

namespace HarmonicMap

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasureSpace E] {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F]

/-- The `eq:all` test field `W_b = P b - K_b u` of `main.tex` `lem:pairs`. -/
noncomputable def linkTestField (u : E → F) (b : F) : E → F :=
  fun ξ => (b - ⟪u ξ, b⟫ • u ξ) - (⟪sphereAverage u, u ξ⟫ • b - ⟪b, u ξ⟫ • sphereAverage u)

end HarmonicMap
