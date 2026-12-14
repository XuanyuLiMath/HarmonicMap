module

public import HarmonicMap.Defs.GradInner
public import Mathlib.Analysis.Calculus.Gradient.Basic

/-!
# Polarization of `gradNormSq`

`|∇(f + g)|² = |∇f|² + 2 ⟨∇f, ∇g⟩ + |∇g|²` pointwise, for maps differentiable at the point.
-/

open scoped RealInnerProductSpace

@[expose] public section

namespace HarmonicMap

/-- On the diagonal, the polarized gradient inner product is the Dirichlet density. -/
theorem gradInner_self {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F]
    (f : E → F) (x : E) : gradInner f f x = gradNormSq f x := by
  sorry

/-- Adding a constant does not change the Dirichlet density. -/
theorem gradNormSq_const_add {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F]
    (c : F) (f : E → F) : gradNormSq (fun x => c + f x) = gradNormSq f := by
  sorry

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

/-- Leibniz rule for `gradNormSq` of a scalar times a vector field:
`|∇(φG)|² = ‖∇φ‖²‖G‖² + 2 φ ⟪G, DG(∇φ)⟫ + φ² |∇G|²`. -/
theorem gradNormSq_smul_apply {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F]
    (φ : E → ℝ) (G : E → F) {x : E}
    (hφ : DifferentiableAt ℝ φ x) (hG : DifferentiableAt ℝ G x) :
    gradNormSq (fun y => φ y • G y) x =
      ‖gradient φ x‖ ^ 2 * ‖G x‖ ^ 2
        + 2 * φ x * ⟪G x, fderiv ℝ G x (gradient φ x)⟫
        + φ x ^ 2 * gradNormSq G x := by
  sorry

/-- The gradient of a radial function: `∇(η ∘ ‖·‖)(x) = η'(‖x‖) · x / ‖x‖` for `x ≠ 0`. -/
theorem gradient_comp_norm {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] (η : ℝ → ℝ) {x : E} (hx : x ≠ 0)
    (hη : DifferentiableAt ℝ η ‖x‖) :
    gradient (fun y => η ‖y‖) x = deriv η ‖x‖ • (‖x‖⁻¹ • x) := by
  sorry

/-- `gradInner` is symmetric. -/
theorem gradInner_comm {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F]
    (f g : E → F) (x : E) : gradInner f g x = gradInner g f x := by
  sorry

/-- Pointwise polarization of `gradNormSq` for a difference. -/
theorem gradNormSq_sub {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F]
    (f g : E → F) (x : E) (hf : DifferentiableAt ℝ f x) (hg : DifferentiableAt ℝ g x) :
    gradNormSq (f - g) x = gradNormSq f x - 2 * gradInner f g x + gradNormSq g x := by
  sorry

end HarmonicMap
