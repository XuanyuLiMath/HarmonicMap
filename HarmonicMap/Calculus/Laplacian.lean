module

public import HarmonicMap.Defs.Calculus
public import HarmonicMap.Calculus.GradInner
public import Mathlib.Analysis.Calculus.Gradient.Basic
public import Mathlib.Analysis.InnerProductSpace.Calculus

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

/-- `Δ` commutes with a directional derivative: `Δ(∂_a f) = ∂_a(Δf)` for `f` of class `C³`. -/
theorem laplacian_fderiv_apply {f : E → F} {x : E} (hf : ContDiffAt ℝ 3 f x) (a : E) :
    Δ (fun y => fderiv ℝ f y a) x = fderiv ℝ (Δ f) x a := by
  sorry

/-- `|∇f|²` is smooth where `f` is. -/
theorem contDiffOn_gradNormSq {f : E → F} {s : Set E} (hf : ContDiffOn ℝ ∞ f s) (hs : IsOpen s) :
    ContDiffOn ℝ ∞ (gradNormSq f) s := by
  sorry

end HarmonicMap
