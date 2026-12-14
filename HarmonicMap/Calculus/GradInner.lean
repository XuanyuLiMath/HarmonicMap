module

public import HarmonicMap.Defs.GradInner
public import Mathlib.Analysis.Calculus.Gradient.Basic
public import Mathlib.Analysis.InnerProductSpace.Calculus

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
  simp only [gradInner, gradNormSq]
  exact Finset.sum_congr rfl fun i _ => real_inner_self_eq_norm_sq _

/-- Adding a constant does not change the Dirichlet density. -/
theorem gradNormSq_const_add {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F]
    (c : F) (f : E → F) : gradNormSq (fun x => c + f x) = gradNormSq f := by
  funext x
  simp only [gradNormSq, fderiv_const_add]

/-- Pointwise polarization of `gradNormSq` for a sum. -/
theorem gradNormSq_add {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F]
    (f g : E → F) (x : E) (hf : DifferentiableAt ℝ f x) (hg : DifferentiableAt ℝ g x) :
    gradNormSq (f + g) x = gradNormSq f x + 2 * gradInner f g x + gradNormSq g x := by
  have hfd : fderiv ℝ (f + g) x = fderiv ℝ f x + fderiv ℝ g x := fderiv_add hf hg
  simp only [gradNormSq, gradInner, hfd]
  rw [Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  have happ : (fderiv ℝ f x + fderiv ℝ g x) (stdOrthonormalBasis ℝ E i)
      = fderiv ℝ f x (stdOrthonormalBasis ℝ E i)
        + fderiv ℝ g x (stdOrthonormalBasis ℝ E i) := rfl
  rw [happ, norm_add_sq_real]

/-- Componentwise split of the Dirichlet density of a degree-0 extension over an orthonormal
basis of the target: `|∇ homExt g|² = ∑ᵢ |∇ homExt ⟪g, bᵢ⟫|²`. -/
theorem gradNormSq_homExt_eq_sum_inner {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F] [FiniteDimensional ℝ F]
    (g : E → F) (x : E) (hx : DifferentiableAt ℝ (homExt g) x) :
    gradNormSq (homExt g) x
      = ∑ i, gradNormSq (homExt (fun y => ⟪g y, stdOrthonormalBasis ℝ F i⟫)) x := by
  have hD : HasFDerivAt (homExt g) (fderiv ℝ (homExt g) x) x := hx.hasFDerivAt
  -- The `i`-th component is `homExt ⟪g ·, bᵢ⟫ = ⟪homExt g ·, bᵢ⟫` (definitionally), whose
  -- derivative at `x` sends `eⱼ` to `⟪D(homExt g)(x) eⱼ, bᵢ⟫` (the constant `bᵢ` contributes 0).
  have happ : ∀ i j,
      fderiv ℝ (homExt (fun y => ⟪g y, stdOrthonormalBasis ℝ F i⟫)) x (stdOrthonormalBasis ℝ E j)
        = ⟪fderiv ℝ (homExt g) x (stdOrthonormalBasis ℝ E j), stdOrthonormalBasis ℝ F i⟫ := by
    intro i j
    have hconst : HasFDerivAt (fun _ : E => stdOrthonormalBasis ℝ F i) (0 : E →L[ℝ] F) x :=
      hasFDerivAt_const _ _
    have h : HasFDerivAt (homExt (fun y => ⟪g y, stdOrthonormalBasis ℝ F i⟫)) _ x :=
      hD.inner ℝ hconst
    rw [h.fderiv]
    simp
  -- Unfold `gradNormSq`, swap the order of summation and apply Parseval in the target.
  simp only [gradNormSq]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [← OrthonormalBasis.sum_sq_norm_inner_left (stdOrthonormalBasis ℝ F)
    (fderiv ℝ (homExt g) x (stdOrthonormalBasis ℝ E j))]
  exact Finset.sum_congr rfl fun i _ => by rw [happ i j]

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
  -- `‖c • y‖² = c² ‖y‖²` for a real scalar `c`.
  have hnsq : ∀ (c : ℝ) (y : F), ‖c • y‖ ^ 2 = c ^ 2 * ‖y‖ ^ 2 := fun c y => by
    rw [norm_smul, mul_pow, Real.norm_eq_abs, sq_abs]
  -- Leibniz (product) rule for the Fréchet derivative, applied to the `i`-th basis vector:
  -- `D(φG)(x) eᵢ = φ(x) • DG(x) eᵢ + (Dφ(x) eᵢ) • G(x)`.
  have happ : ∀ i, fderiv ℝ (fun y => φ y • G y) x (stdOrthonormalBasis ℝ E i)
      = φ x • fderiv ℝ G x (stdOrthonormalBasis ℝ E i)
        + fderiv ℝ φ x (stdOrthonormalBasis ℝ E i) • G x := by
    intro i
    rw [fderiv_fun_smul hφ hG]
    rfl
  -- Expanding `∇φ` in the basis and applying the linear map `DG(x)`:
  -- `DG(x) (∇φ(x)) = ∑ᵢ (Dφ(x) eᵢ) • DG(x) eᵢ`.
  have hcross : fderiv ℝ G x (gradient φ x)
      = ∑ i, fderiv ℝ φ x (stdOrthonormalBasis ℝ E i)
          • fderiv ℝ G x (stdOrthonormalBasis ℝ E i) := by
    conv_lhs => rw [← (stdOrthonormalBasis ℝ E).sum_repr' (gradient φ x)]
    rw [map_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [map_smul, real_inner_comm, inner_gradient_left]
  -- The cross sum collapses to `⟪G x, DG(x) (∇φ(x))⟫`.
  have hcrosssum : ∑ i, fderiv ℝ φ x (stdOrthonormalBasis ℝ E i)
        * ⟪G x, fderiv ℝ G x (stdOrthonormalBasis ℝ E i)⟫
      = ⟪G x, fderiv ℝ G x (gradient φ x)⟫ := by
    rw [hcross, inner_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [real_inner_smul_right]
  -- Parseval: `∑ᵢ (Dφ(x) eᵢ)² = ‖∇φ(x)‖²`.
  have hgradsum : ∑ i, fderiv ℝ φ x (stdOrthonormalBasis ℝ E i) ^ 2 = ‖gradient φ x‖ ^ 2 := by
    rw [← (stdOrthonormalBasis ℝ E).sum_sq_inner_left (gradient φ x)]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [inner_gradient_left]
  -- `∑ᵢ ‖DG(x) eᵢ‖² = |∇G|²(x)` by definition of `gradNormSq`.
  have hGsum : ∑ i, ‖fderiv ℝ G x (stdOrthonormalBasis ℝ E i)‖ ^ 2 = gradNormSq G x := by
    simp only [gradNormSq]
  -- Expand the Dirichlet density of `φG` summand-by-summand.
  have hLHS : gradNormSq (fun y => φ y • G y) x
      = ∑ i, (φ x ^ 2 * ‖fderiv ℝ G x (stdOrthonormalBasis ℝ E i)‖ ^ 2
          + 2 * φ x * (fderiv ℝ φ x (stdOrthonormalBasis ℝ E i)
              * ⟪G x, fderiv ℝ G x (stdOrthonormalBasis ℝ E i)⟫)
          + fderiv ℝ φ x (stdOrthonormalBasis ℝ E i) ^ 2 * ‖G x‖ ^ 2) := by
    simp only [gradNormSq]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [happ i, norm_add_sq_real, hnsq, hnsq, real_inner_smul_left, real_inner_smul_right,
      real_inner_comm (G x) (fderiv ℝ G x (stdOrthonormalBasis ℝ E i))]
    ring
  rw [hLHS, Finset.sum_add_distrib, Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum,
    ← Finset.sum_mul, hcrosssum, hgradsum, hGsum]
  ring

/-- The gradient of a radial function: `∇(η ∘ ‖·‖)(x) = η'(‖x‖) · x / ‖x‖` for `x ≠ 0`. -/
theorem gradient_comp_norm {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] (η : ℝ → ℝ) {x : E} (hx : x ≠ 0)
    (hη : DifferentiableAt ℝ η ‖x‖) :
    gradient (fun y => η ‖y‖) x = deriv η ‖x‖ • (‖x‖⁻¹ • x) := by
  have hxn : ‖x‖ ≠ 0 := norm_ne_zero_iff.mpr hx
  have hx2 : ‖x‖ ^ 2 ≠ 0 := pow_ne_zero 2 hxn
  -- `‖·‖ = √(‖·‖²)` as functions.
  have e1 : (fun y : E => ‖y‖) = (fun y : E => Real.sqrt (‖y‖ ^ 2)) := by
    funext y; rw [Real.sqrt_sq (norm_nonneg y)]
  -- Derivative of the norm at `x ≠ 0` via `√` composed with `‖·‖²`.
  have hnorm : HasFDerivAt (fun y : E => ‖y‖)
      ((1 / (2 * Real.sqrt (‖x‖ ^ 2))) • (2 • innerSL ℝ x)) x := by
    rw [e1]; exact (hasStrictFDerivAt_norm_sq x).hasFDerivAt.sqrt hx2
  -- Chain rule with `η`.
  have key : HasFDerivAt (fun y : E => η ‖y‖)
      (deriv η ‖x‖ • ((1 / (2 * Real.sqrt (‖x‖ ^ 2))) • (2 • innerSL ℝ x))) x :=
    hη.hasDerivAt.comp_hasFDerivAt x hnorm
  -- Identify the gradient by inner-product extensionality.
  apply ext_inner_right ℝ
  intro v
  rw [inner_gradient_left, key.fderiv, Real.sqrt_sq (norm_nonneg x)]
  simp only [smul_apply, innerSL_apply_apply, nsmul_eq_mul, Nat.cast_ofNat, smul_eq_mul,
    real_inner_smul_left]
  field_simp

/-- `gradInner` is symmetric. -/
theorem gradInner_comm {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F]
    (f g : E → F) (x : E) : gradInner f g x = gradInner g f x := by
  simp only [gradInner]
  exact Finset.sum_congr rfl fun i _ => real_inner_comm _ _

/-- Pointwise polarization of `gradNormSq` for a difference. -/
theorem gradNormSq_sub {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F]
    (f g : E → F) (x : E) (hf : DifferentiableAt ℝ f x) (hg : DifferentiableAt ℝ g x) :
    gradNormSq (f - g) x = gradNormSq f x - 2 * gradInner f g x + gradNormSq g x := by
  have hfd : fderiv ℝ (f - g) x = fderiv ℝ f x - fderiv ℝ g x := fderiv_sub hf hg
  simp only [gradNormSq, gradInner, hfd]
  rw [Finset.mul_sum, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  have happ : (fderiv ℝ f x - fderiv ℝ g x) (stdOrthonormalBasis ℝ E i)
      = fderiv ℝ f x (stdOrthonormalBasis ℝ E i)
        - fderiv ℝ g x (stdOrthonormalBasis ℝ E i) := rfl
  rw [happ, norm_sub_sq_real]

end HarmonicMap
