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
  have hDf : ContinuousOn (fderiv ℝ f) s :=
    hf.continuousOn_fderiv_of_isOpen hs (by exact_mod_cast le_top)
  have hDg : ContinuousOn (fderiv ℝ g) s :=
    hg.continuousOn_fderiv_of_isOpen hs (by exact_mod_cast le_top)
  exact continuousOn_finsetSum Finset.univ fun i _ =>
    (hDf.clm_apply continuousOn_const).inner (hDg.clm_apply continuousOn_const)

/-- The Laplacian of a map smooth on an open set is continuous there. -/
theorem continuousOn_laplacian_of_contDiffOn {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] {F : Type*} [NormedAddCommGroup F]
    [InnerProductSpace ℝ F] {f : E → F} {s : Set E} (hf : ContDiffOn ℝ ∞ f s) (hs : IsOpen s) :
    ContinuousOn (Δ f) s := by
  rw [InnerProductSpace.laplacian_eq_iteratedFDeriv_stdOrthonormalBasis]
  have hcont : ContinuousOn (iteratedFDeriv ℝ 2 f) s :=
    ContinuousOn.continuousOn_iteratedFDeriv hf hs (by simp)
  exact continuousOn_finsetSum Finset.univ fun i _ =>
    hcont.eval_const ![stdOrthonormalBasis ℝ E i, stdOrthonormalBasis ℝ E i]

end HarmonicMap
