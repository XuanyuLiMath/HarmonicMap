module

public import HarmonicMap.Defs.Calculus
public import HarmonicMap.Calculus.GradInner
public import Mathlib.Analysis.Calculus.Gradient.Basic
public import Mathlib.Analysis.InnerProductSpace.Calculus
public import Mathlib.Analysis.Calculus.FDeriv.Symmetric

/-!
# Pointwise rules for the Laplacian

The product rule, the Laplacian of the norm, and the commutation of `Δ` with a directional
derivative. They give the equation satisfied by the conformal fields `Z_a` (`main.tex` lines
390–395).
-/

open scoped ContDiff Laplacian RealInnerProductSpace

@[expose] public section

namespace HarmonicMap

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F]

omit [FiniteDimensional ℝ E] in
/-- The bilinear second derivative applied to `(v, w)` equals the derivative in direction `v` of
the directional derivative in direction `w`. -/
private theorem fderiv_fderiv_apply_eq_aux {F' : Type*} [NormedAddCommGroup F'] [NormedSpace ℝ F']
    (f : E → F') (x : E) (hf : DifferentiableAt ℝ (fderiv ℝ f) x) (v w : E) :
    fderiv ℝ (fderiv ℝ f) x v w = fderiv ℝ (fun y => fderiv ℝ f y w) x v := by
  have hdir : HasFDerivAt (fun y => (fderiv ℝ f y) w)
      ((fderiv ℝ (fderiv ℝ f) x).flip w) x := by
    have h := hf.hasFDerivAt.clm_apply (hasFDerivAt_const w x)
    simpa only [ContinuousLinearMap.comp_zero, zero_add] using h
  rw [hdir.fderiv, ContinuousLinearMap.flip_apply]

/-- The Laplacian expressed as a sum of single-direction second derivatives over the standard
orthonormal basis. -/
private theorem laplacian_eq_sum_dir {F' : Type*} [NormedAddCommGroup F'] [NormedSpace ℝ F']
    (f : E → F') (x : E) (hf : ContDiffAt ℝ 2 f x) :
    Δ f x = ∑ i, fderiv ℝ (fun y => fderiv ℝ f y (stdOrthonormalBasis ℝ E i))
      x (stdOrthonormalBasis ℝ E i) := by
  have hdf : DifferentiableAt ℝ (fderiv ℝ f) x :=
    (hf.fderiv_right (m := 1) (by norm_num)).differentiableAt (by norm_num)
  have hl := congrFun (InnerProductSpace.laplacian_eq_iteratedFDeriv_stdOrthonormalBasis f) x
  rw [hl]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [iteratedFDeriv_two_apply]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one]
  exact fderiv_fderiv_apply_eq_aux f x hdf _ _

omit [FiniteDimensional ℝ E] in
/-- The single-direction second derivative of a product `φ • G`:
`∂_v ∂_w (φ G) = φ ∂_v ∂_w G + (∂_v φ)(∂_w G) + (∂_w φ)(∂_v G) + (∂_v ∂_w φ) G`. -/
private theorem second_dir_smul {φ : E → ℝ} {G : E → F} {x : E}
    (hφ : ContDiffAt ℝ 2 φ x) (hG : ContDiffAt ℝ 2 G x) (v w : E) :
    fderiv ℝ (fun y => fderiv ℝ (fun z => φ z • G z) y w) x v
      = φ x • fderiv ℝ (fun y => fderiv ℝ G y w) x v
        + fderiv ℝ φ x v • fderiv ℝ G x w
        + fderiv ℝ φ x w • fderiv ℝ G x v
        + fderiv ℝ (fun y => fderiv ℝ φ y w) x v • G x := by
  have hφ' : DifferentiableAt ℝ φ x := hφ.differentiableAt (by norm_num)
  have hG' : DifferentiableAt ℝ G x := hG.differentiableAt (by norm_num)
  have hDG : DifferentiableAt ℝ (fderiv ℝ G) x :=
    (hG.fderiv_right (m := 1) (by norm_num)).differentiableAt (by norm_num)
  have hDφ : DifferentiableAt ℝ (fderiv ℝ φ) x :=
    (hφ.fderiv_right (m := 1) (by norm_num)).differentiableAt (by norm_num)
  have hg1 : DifferentiableAt ℝ (fun y => fderiv ℝ G y w) x :=
    hDG.clm_apply (differentiableAt_const w)
  have hg2 : DifferentiableAt ℝ (fun y => fderiv ℝ φ y w) x :=
    hDφ.clm_apply (differentiableAt_const w)
  have hQ1 : DifferentiableAt ℝ (fun y => φ y • fderiv ℝ G y w) x := hφ'.smul hg1
  have hQ2 : DifferentiableAt ℝ (fun y => fderiv ℝ φ y w • G y) x := hg2.smul hG'
  have hev : (fun y => fderiv ℝ (fun z => φ z • G z) y w)
      =ᶠ[nhds x] (fun y => φ y • fderiv ℝ G y w + fderiv ℝ φ y w • G y) := by
    filter_upwards [hφ.eventually (by simp), hG.eventually (by simp)] with y hy1 hy2
    rw [fderiv_fun_smul (hy1.differentiableAt (by norm_num)) (hy2.differentiableAt (by norm_num))]
    simp [ContinuousLinearMap.smulRight_apply]
  rw [hev.fderiv_eq, fderiv_fun_add hQ1 hQ2, fderiv_fun_smul hφ' hg1, fderiv_fun_smul hg2 hG']
  simp only [add_apply, smul_apply, ContinuousLinearMap.smulRight_apply]
  abel

/-- Product rule: `Δ(φ G) = φ ΔG + 2 DG(∇φ) + (Δφ) G`. -/
theorem laplacian_fun_smul {φ : E → ℝ} {G : E → F} {x : E} (hφ : ContDiffAt ℝ 2 φ x)
    (hG : ContDiffAt ℝ 2 G x) :
    Δ (fun y => φ y • G y) x
      = φ x • Δ G x + (2 : ℝ) • fderiv ℝ G x (gradient φ x) + Δ φ x • G x := by
  have hH : ContDiffAt ℝ 2 (fun y => φ y • G y) x := hφ.smul hG
  -- expand the gradient of `φ` in the orthonormal basis
  have hcross : fderiv ℝ G x (gradient φ x)
      = ∑ i, fderiv ℝ φ x (stdOrthonormalBasis ℝ E i)
          • fderiv ℝ G x (stdOrthonormalBasis ℝ E i) := by
    conv_lhs => rw [← (stdOrthonormalBasis ℝ E).sum_repr' (gradient φ x)]
    rw [map_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [map_smul, real_inner_comm, inner_gradient_left]
  rw [laplacian_eq_sum_dir _ x hH, laplacian_eq_sum_dir _ x hG, laplacian_eq_sum_dir _ x hφ,
    hcross]
  rw [Finset.smul_sum, Finset.sum_smul, Finset.smul_sum,
    ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [second_dir_smul hφ hG (stdOrthonormalBasis ℝ E i) (stdOrthonormalBasis ℝ E i), two_smul]
  abel

/-- `Δ|x| = (dim E - 1) / |x|` off the origin. -/
theorem laplacian_norm {x : E} (hx : x ≠ 0) :
    Δ (fun y : E => ‖y‖) x = ((Module.finrank ℝ E : ℝ) - 1) / ‖x‖ := by
  have hxn : ‖x‖ ≠ 0 := norm_ne_zero_iff.mpr hx
  have hf : ContDiffAt ℝ 2 (fun y : E => ‖y‖) x := contDiffAt_norm ℝ hx
  -- The Laplacian of `‖·‖²` is `2 · dim E`.
  have hsqcont : ContDiffAt ℝ 2 (fun y : E => ‖y‖ ^ 2) x := (contDiff_norm_sq ℝ).contDiffAt
  have hsq : Δ (fun y : E => ‖y‖ ^ 2) x = 2 * (Module.finrank ℝ E : ℝ) := by
    rw [laplacian_eq_sum_dir (fun y : E => ‖y‖ ^ 2) x hsqcont]
    have hterm : ∀ i, fderiv ℝ
        (fun y : E => fderiv ℝ (fun z : E => ‖z‖ ^ 2) y (stdOrthonormalBasis ℝ E i))
        x (stdOrthonormalBasis ℝ E i) = 2 := by
      intro i
      have hfun : (fun y : E => fderiv ℝ (fun z : E => ‖z‖ ^ 2) y (stdOrthonormalBasis ℝ E i))
          = ((2 : ℝ) • innerSL ℝ (stdOrthonormalBasis ℝ E i) : E →L[ℝ] ℝ) := by
        funext y
        rw [fderiv_norm_sq_apply]
        simp [innerSL_apply_apply, real_inner_comm y (stdOrthonormalBasis ℝ E i)]
      rw [hfun, ContinuousLinearMap.fderiv]
      simp [innerSL_apply_apply, (stdOrthonormalBasis ℝ E).norm_eq_one i]
    rw [Finset.sum_congr rfl fun i _ => hterm i, Finset.sum_const, Finset.card_univ,
      Fintype.card_fin, nsmul_eq_mul]
    ring
  -- The gradient of the norm is the radial unit vector (reusing `gradient_comp_norm`).
  have hgrad : gradient (fun y : E => ‖y‖) x = ‖x‖⁻¹ • x := by
    simpa using gradient_comp_norm (E := E) (fun r => r) hx differentiableAt_id
  -- The cross term `D‖·‖(∇‖·‖) = 1`.
  have hcross : fderiv ℝ (fun y : E => ‖y‖) x (gradient (fun y : E => ‖y‖) x) = 1 := by
    rw [← inner_gradient_left, hgrad, real_inner_smul_left, real_inner_smul_right,
      real_inner_self_eq_norm_mul_norm]
    field_simp
  -- Product rule with `φ = G = ‖·‖`.
  have hprod := laplacian_fun_smul (φ := fun y : E => ‖y‖) (G := fun y : E => ‖y‖) hf hf
  have hfun2 : (fun y : E => ‖y‖ • ‖y‖) = fun y : E => ‖y‖ ^ 2 := by
    funext y; rw [smul_eq_mul, pow_two]
  rw [hfun2, hsq, hcross] at hprod
  simp only [smul_eq_mul, mul_one] at hprod
  rw [eq_div_iff hxn]
  linarith [hprod, mul_comm ‖x‖ (Δ (fun y : E => ‖y‖) x)]

omit [FiniteDimensional ℝ E] in
/-- Derivative of a pointwise-evaluated continuous-linear-map-valued function:
`∂_v (y ↦ K y w) = (∂_v K) w`. This generalises `fderiv_fderiv_apply_eq_aux` from `fderiv ℝ f`
to an arbitrary differentiable `K`. -/
private theorem fderiv_clm_apply_const {G : Type*} [NormedAddCommGroup G] [NormedSpace ℝ G]
    (K : E → E →L[ℝ] G) {x : E} (hK : DifferentiableAt ℝ K x) (v w : E) :
    fderiv ℝ K x v w = fderiv ℝ (fun y => K y w) x v := by
  have hdir : HasFDerivAt (fun y => (K y) w) ((fderiv ℝ K x).flip w) x := by
    have h := hK.hasFDerivAt.clm_apply (hasFDerivAt_const w x)
    simpa only [ContinuousLinearMap.comp_zero, zero_add] using h
  rw [hdir.fderiv, ContinuousLinearMap.flip_apply]

omit [FiniteDimensional ℝ E] in
/-- A single-direction third derivative, evaluated on two further directions, equals the full
third `fderiv` applied to the three directions:
`∂_u (z ↦ D²f(z)(v)(w)) = D³f(x)(u)(v)(w)`. -/
private theorem third_deriv_eval {f : E → F} {x : E}
    (hC : DifferentiableAt ℝ (fderiv ℝ (fderiv ℝ f)) x) (u v w : E) :
    fderiv ℝ (fun z => fderiv ℝ (fderiv ℝ f) z v w) x u
      = fderiv ℝ (fderiv ℝ (fderiv ℝ f)) x u v w := by
  have hBv : DifferentiableAt ℝ (fun z => fderiv ℝ (fderiv ℝ f) z v) x :=
    hC.clm_apply (differentiableAt_const v)
  calc
    fderiv ℝ (fun z => fderiv ℝ (fderiv ℝ f) z v w) x u
        = fderiv ℝ (fun z => fderiv ℝ (fderiv ℝ f) z v) x u w :=
          (fderiv_clm_apply_const (fun z => fderiv ℝ (fderiv ℝ f) z v) hBv u w).symm
    _ = fderiv ℝ (fderiv ℝ (fderiv ℝ f)) x u v w := by
          rw [fderiv_clm_apply_const (fderiv ℝ (fderiv ℝ f)) hC u v]

/-- `Δ` commutes with a directional derivative: `Δ(∂_a f) = ∂_a(Δf)` for `f` of class `C³`. -/
theorem laplacian_fderiv_apply {f : E → F} {x : E} (hf : ContDiffAt ℝ 3 f x) (a : E) :
    Δ (fun y => fderiv ℝ f y a) x = fderiv ℝ (Δ f) x a := by
  -- Smoothness bookkeeping: `f` is `C²`, `fderiv f` is `C²`, `D²f` is differentiable at `x`.
  have hf2 : ContDiffAt ℝ 2 f x := hf.of_le (by norm_num)
  have hDf2 : ContDiffAt ℝ 2 (fderiv ℝ f) x := hf.fderiv_right (m := 2) (by norm_num)
  have hC : DifferentiableAt ℝ (fderiv ℝ (fderiv ℝ f)) x :=
    (hDf2.fderiv_right (m := 1) (by norm_num)).differentiableAt (by norm_num)
  have hga : ContDiffAt ℝ 2 (fun y => fderiv ℝ f y a) x := hDf2.clm_apply contDiffAt_const
  have hev2 : ∀ᶠ y in nhds x, ContDiffAt ℝ 2 f y := hf2.eventually (by simp)
  -- `Δ f` agrees near `x` with the sum of single-direction second derivatives.
  have hΔev : (Δ f) =ᶠ[nhds x]
      fun y => ∑ i, fderiv ℝ (fderiv ℝ f) y (stdOrthonormalBasis ℝ E i)
        (stdOrthonormalBasis ℝ E i) := by
    filter_upwards [hev2] with y hy2
    have hdfy : DifferentiableAt ℝ (fderiv ℝ f) y :=
      (hy2.fderiv_right (m := 1) (by norm_num)).differentiableAt (by norm_num)
    rw [laplacian_eq_sum_dir f y hy2]
    exact Finset.sum_congr rfl fun i _ =>
      (fderiv_fderiv_apply_eq_aux f y hdfy (stdOrthonormalBasis ℝ E i)
        (stdOrthonormalBasis ℝ E i)).symm
  -- RHS: differentiate that sum in direction `a`, giving `∑ᵢ D³f(x)(a)(eᵢ)(eᵢ)`.
  have hRHS : fderiv ℝ (Δ f) x a
      = ∑ i, fderiv ℝ (fderiv ℝ (fderiv ℝ f)) x a (stdOrthonormalBasis ℝ E i)
        (stdOrthonormalBasis ℝ E i) := by
    have hdiff : ∀ i ∈ (Finset.univ : Finset (Fin (Module.finrank ℝ E))),
        DifferentiableAt ℝ (fun y => fderiv ℝ (fderiv ℝ f) y (stdOrthonormalBasis ℝ E i)
          (stdOrthonormalBasis ℝ E i)) x :=
      fun i _ => (hC.clm_apply (differentiableAt_const _)).clm_apply (differentiableAt_const _)
    rw [hΔev.fderiv_eq, fderiv_fun_sum hdiff, sum_apply]
    exact Finset.sum_congr rfl fun i _ =>
      third_deriv_eval hC a (stdOrthonormalBasis ℝ E i) (stdOrthonormalBasis ℝ E i)
  -- LHS: expand `Δ(∂_a f)` directly, giving `∑ᵢ D³f(x)(eᵢ)(eᵢ)(a)`.
  have hLHS : Δ (fun y => fderiv ℝ f y a) x
      = ∑ i, fderiv ℝ (fderiv ℝ (fderiv ℝ f)) x (stdOrthonormalBasis ℝ E i)
        (stdOrthonormalBasis ℝ E i) a := by
    rw [laplacian_eq_sum_dir (fun y => fderiv ℝ f y a) x hga]
    refine Finset.sum_congr rfl fun i _ => ?_
    have hee : (fun z => fderiv ℝ (fun y => fderiv ℝ f y a) z (stdOrthonormalBasis ℝ E i))
        =ᶠ[nhds x] fun z => fderiv ℝ (fderiv ℝ f) z (stdOrthonormalBasis ℝ E i) a := by
      filter_upwards [hev2] with z hz2
      have hdfz : DifferentiableAt ℝ (fderiv ℝ f) z :=
        (hz2.fderiv_right (m := 1) (by norm_num)).differentiableAt (by norm_num)
      exact (fderiv_fderiv_apply_eq_aux f z hdfz (stdOrthonormalBasis ℝ E i) a).symm
    rw [hee.fderiv_eq, third_deriv_eval hC (stdOrthonormalBasis ℝ E i)
      (stdOrthonormalBasis ℝ E i) a]
  -- Combine: the two sums are equal term by term by symmetry of the third derivative.
  rw [hLHS, hRHS]
  have hsym1 : IsSymmSndFDerivAt ℝ (fderiv ℝ f) x := hDf2.isSymmSndFDerivAt (by simp)
  refine Finset.sum_congr rfl fun i _ => ?_
  -- Swap the last two slots (symmetry of `D²f` on a neighbourhood).
  have heeB : (fun z => fderiv ℝ (fderiv ℝ f) z (stdOrthonormalBasis ℝ E i) a)
      =ᶠ[nhds x] fun z => fderiv ℝ (fderiv ℝ f) z a (stdOrthonormalBasis ℝ E i) := by
    filter_upwards [hev2] with z hz2
    exact (hz2.isSymmSndFDerivAt (by simp)).eq (stdOrthonormalBasis ℝ E i) a
  have hswap23 : fderiv ℝ (fderiv ℝ (fderiv ℝ f)) x (stdOrthonormalBasis ℝ E i)
        (stdOrthonormalBasis ℝ E i) a
      = fderiv ℝ (fderiv ℝ (fderiv ℝ f)) x (stdOrthonormalBasis ℝ E i) a
        (stdOrthonormalBasis ℝ E i) := by
    rw [← third_deriv_eval hC (stdOrthonormalBasis ℝ E i) (stdOrthonormalBasis ℝ E i) a,
        ← third_deriv_eval hC (stdOrthonormalBasis ℝ E i) a (stdOrthonormalBasis ℝ E i),
        heeB.fderiv_eq]
  -- Swap the first two slots (symmetry of the second derivative of `fderiv f`).
  rw [hswap23, hsym1.eq (stdOrthonormalBasis ℝ E i) a]

/-- `|∇f|²` is smooth where `f` is. -/
theorem contDiffOn_gradNormSq {f : E → F} {s : Set E} (hf : ContDiffOn ℝ ∞ f s) (hs : IsOpen s) :
    ContDiffOn ℝ ∞ (gradNormSq f) s := by
  -- `fderiv ℝ f` is `C^∞` on the open set `s`.
  have hDf : ContDiffOn ℝ ∞ (fderiv ℝ f) s :=
    ((contDiffOn_infty_iff_fderiv_of_isOpen hs).1 hf).2
  unfold gradNormSq
  refine ContDiffOn.sum fun i _ => ?_
  -- Each summand `x ↦ ‖Df(x) eᵢ‖²` is `C^∞`: evaluate the smooth `Df` at the constant `eᵢ`,
  -- then take the squared norm.
  exact (hDf.clm_apply contDiffOn_const).norm_sq ℝ

end HarmonicMap
