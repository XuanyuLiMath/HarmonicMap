module

public import HarmonicMap.Defs.GradInner

/-!
# Continuity of `gradInner` and of the Laplacian

On an open set where the maps are `C^∞`, the polarized gradient inner product and the Laplacian
are continuous. Used to integrate these densities over compact annuli in polar coordinates.
-/

open scoped ContDiff Laplacian

@[expose] public section

namespace HarmonicMap

/-- `gradInner f g` is continuous on an open set where `f` and `g` are smooth. -/
theorem continuousOn_gradInner {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F]
    {f g : E → F} {s : Set E} (hf : ContDiffOn ℝ ∞ f s) (hg : ContDiffOn ℝ ∞ g s)
    (hs : IsOpen s) :
    ContinuousOn (gradInner f g) s := by
  sorry

/-- The Laplacian of a map smooth on an open set is continuous there. -/
theorem continuousOn_laplacian_of_contDiffOn {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] {F : Type*} [NormedAddCommGroup F]
    [InnerProductSpace ℝ F] {f : E → F} {s : Set E} (hf : ContDiffOn ℝ ∞ f s) (hs : IsOpen s) :
    ContinuousOn (Δ f) s := by
  sorry

end HarmonicMap
