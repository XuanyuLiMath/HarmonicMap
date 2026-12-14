module

public import HarmonicMap.Defs.Calculus

/-!
# Polarized gradient inner product

`gradInner f g x = ∑ᵢ ⟪Df(x) eᵢ, Dg(x) eᵢ⟫`, the bilinear companion of `gradNormSq`
(`gradInner f f = gradNormSq f`), computed in `stdOrthonormalBasis ℝ E`.
-/

open scoped RealInnerProductSpace

@[expose] public section

namespace HarmonicMap

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F]

/-- `⟨∇f, ∇g⟩(x) = ∑ᵢ ⟪Df(x) eᵢ, Dg(x) eᵢ⟫` for the standard orthonormal basis `eᵢ` of `E`. -/
noncomputable def gradInner (f g : E → F) (x : E) : ℝ :=
  ∑ i, ⟪fderiv ℝ f x (stdOrthonormalBasis ℝ E i), fderiv ℝ g x (stdOrthonormalBasis ℝ E i)⟫

end HarmonicMap
