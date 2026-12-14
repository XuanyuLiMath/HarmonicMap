module

public import HarmonicMap.Defs.GradInner

/-!
# Polarization of `gradNormSq`

`|∇(f + g)|² = |∇f|² + 2 ⟨∇f, ∇g⟩ + |∇g|²` pointwise, for maps differentiable at the point.
-/

open scoped RealInnerProductSpace

@[expose] public section

namespace HarmonicMap

/-- Pointwise polarization of `gradNormSq` for a sum. -/
theorem gradNormSq_add {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F]
    (f g : E → F) (x : E) (hf : DifferentiableAt ℝ f x) (hg : DifferentiableAt ℝ g x) :
    gradNormSq (f + g) x = gradNormSq f x + 2 * gradInner f g x + gradNormSq g x := by
  sorry

/-- Componentwise split of the Dirichlet density of a degree-0 extension over an orthonormal
basis of the target: `|∇ homExt g|² = ∑ᵢ |∇ homExt ⟪g, bᵢ⟫|²`. -/
theorem gradNormSq_homExt_eq_sum_inner {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F] [FiniteDimensional ℝ F]
    (g : E → F) (x : E) (hx : DifferentiableAt ℝ (homExt g) x) :
    gradNormSq (homExt g) x
      = ∑ i, gradNormSq (homExt (fun y => ⟪g y, stdOrthonormalBasis ℝ F i⟫)) x := by
  sorry

end HarmonicMap
