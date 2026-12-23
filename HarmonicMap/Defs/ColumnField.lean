module

public import Mathlib.Analysis.InnerProductSpace.PiL2

/-!
# The function of a test array

`main.tex` lines 1213–1219 and 1237–1240.
-/

open scoped RealInnerProductSpace

@[expose] public section

namespace HarmonicMap

variable {E F : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [NormedAddCommGroup F]
  [InnerProductSpace ℝ F]

/-- The function `F - χ u` of a test array with `F = N ξ + w₀` and `χ = χ₀ + ⟨ξ, a⟩`
(`main.tex` lines 1213–1219). -/
noncomputable def columnField (u : E → F) (N : E →L[ℝ] F) (w₀ : F) (a : E) (χ₀ : ℝ) : E → F :=
  fun ξ => N ξ + w₀ - (χ₀ + ⟪ξ, a⟫) • u ξ

end HarmonicMap
