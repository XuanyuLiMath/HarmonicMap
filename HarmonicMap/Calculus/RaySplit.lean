module

public import HarmonicMap.Defs.Calculus
public import Mathlib.Analysis.InnerProductSpace.Calculus
public import Mathlib.Analysis.SpecialFunctions.Sqrt
public import Mathlib.Analysis.Calculus.Deriv.Inv

/-!
# The radial and angular parts of `|∇Ψ|²`

`|∇Ψ|²(rξ) = |∂_r Ψ|²(rξ) + r⁻² |dΨ_r|²(ξ)` for `Ψ_r(ζ) = Ψ(rζ)`, used in the converse of `pr:link`
(`main.tex` lines 273–284), and the invariance of `|∇Ψ|²` under linear isometries of the target.
-/

open Metric
open scoped RealInnerProductSpace

@[expose] public section

namespace HarmonicMap

variable {E F : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [NormedAddCommGroup F] [InnerProductSpace ℝ F]

/-- `|∇(L ∘ f)|² = |∇f|²` for a linear isometry equivalence `L` of the target. -/
theorem gradNormSq_linearIsometryEquiv_comp {G : Type*} [NormedAddCommGroup G]
    [InnerProductSpace ℝ G] (L : F ≃ₗᵢ[ℝ] G) (f : E → F) (x : E) :
    gradNormSq (fun y => L (f y)) x = gradNormSq f x := by
  have h : fderiv ℝ (fun y => L (f y)) x
      = (L.toContinuousLinearEquiv : F →L[ℝ] G) ∘L fderiv ℝ f x :=
    L.toContinuousLinearEquiv.comp_fderiv
  simp only [gradNormSq, h]
  refine Finset.sum_congr rfl fun i _ => ?_
  simp

/-- Radial and angular splitting of `|∇Ψ|²` at the point `r ξ`, for `|ξ| = 1` and `r > 0`. -/
theorem gradNormSq_smul_sphere_eq {Ψ : E → F} (hΨ : Differentiable ℝ Ψ) {r : ℝ} (hr : 0 < r)
    {ξ : E} (hξ : ξ ∈ sphere (0 : E) 1) :
    gradNormSq Ψ (r • ξ) = ‖fderiv ℝ Ψ (r • ξ) ξ‖ ^ 2
      + (r ^ 2)⁻¹ * gradNormSq (homExt fun ζ => Ψ (r • ζ)) ξ := by
  have hξn : ‖ξ‖ = 1 := mem_sphere_zero_iff_norm.mp hξ
  -- derivative of the normalization at a unit vector
  have hsq : HasFDerivAt (fun y : E => ‖y‖ ^ 2) (2 • innerSL ℝ ξ) ξ :=
    (hasStrictFDerivAt_norm_sq ξ).hasFDerivAt
  have hinv : HasFDerivAt (fun y : E => (Real.sqrt (‖y‖ ^ 2))⁻¹) (-(innerSL ℝ ξ)) ξ := by
    have h1 := (hasDerivAt_inv (x := Real.sqrt (‖ξ‖ ^ 2))
      (by rw [hξn]; norm_num)).comp_hasFDerivAt ξ
      (hsq.sqrt (by rw [hξn]; norm_num))
    refine h1.congr_fderiv ?_
    ext v
    simp [hξn]
  have hN : HasFDerivAt (fun y : E => ‖y‖⁻¹ • y)
      (ContinuousLinearMap.id ℝ E - (innerSL ℝ ξ).smulRight ξ) ξ := by
    have h1 := hinv.smul (hasFDerivAt_id ξ)
    have h2 : ((fun y : E => (Real.sqrt (‖y‖ ^ 2))⁻¹) • id) = fun y : E => ‖y‖⁻¹ • y := by
      funext y
      simp only [Pi.smul_apply', Real.sqrt_sq (norm_nonneg y), id]
    rw [h2] at h1
    refine h1.congr_fderiv ?_
    ext v
    simp [hξn, sub_eq_add_neg]
  set T := fderiv ℝ Ψ (r • ξ) with hT
  have hcomp : HasFDerivAt (homExt fun ζ => Ψ (r • ζ))
      (T ∘L (r • (ContinuousLinearMap.id ℝ E - (innerSL ℝ ξ).smulRight ξ))) ξ := by
    have h1 : HasFDerivAt (fun y : E => r • (‖y‖⁻¹ • y)) _ ξ := hN.const_smul r
    have h2 : HasFDerivAt Ψ T (r • (‖ξ‖⁻¹ • ξ)) := by
      rw [hξn, inv_one, one_smul]; exact (hΨ _).hasFDerivAt
    exact h2.comp ξ h1
  set e := stdOrthonormalBasis ℝ E with he
  have hT1 : ∑ i, (⟪ξ, e i⟫ : ℝ) * ⟪T (e i), T ξ⟫ = ‖T ξ‖ ^ 2 := by
    have h1 : T ξ = ∑ i, (⟪e i, ξ⟫ : ℝ) • T (e i) := by
      conv_lhs => rw [← e.sum_repr' ξ, map_sum]
      simp
    have h2 : (⟪∑ i, (⟪e i, ξ⟫ : ℝ) • T (e i), T ξ⟫ : ℝ) = ‖T ξ‖ ^ 2 := by
      rw [← h1, real_inner_self_eq_norm_sq]
    rw [← h2, sum_inner]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [real_inner_smul_left, real_inner_comm]
  have hone : ∑ i, (⟪ξ, e i⟫ : ℝ) ^ 2 = 1 := by
    rw [e.sum_sq_inner_left, hξn]; norm_num
  have hterm : ∀ i,
      ‖(T ∘L (r • (ContinuousLinearMap.id ℝ E - (innerSL ℝ ξ).smulRight ξ))) (e i)‖ ^ 2
      = r ^ 2 * (‖T (e i)‖ ^ 2 - 2 * ((⟪ξ, e i⟫ : ℝ) * ⟪T (e i), T ξ⟫)
          + (⟪ξ, e i⟫ : ℝ) ^ 2 * ‖T ξ‖ ^ 2) := fun i => by
    have h1 : (T ∘L (r • (ContinuousLinearMap.id ℝ E - (innerSL ℝ ξ).smulRight ξ))) (e i)
        = r • (T (e i) - (⟪ξ, e i⟫ : ℝ) • T ξ) := by
      simp [smul_sub]
    rw [h1, norm_smul, mul_pow, Real.norm_eq_abs, sq_abs, norm_sub_sq_real, real_inner_smul_right,
      norm_smul, mul_pow, Real.norm_eq_abs, sq_abs]
  have hsum : gradNormSq (homExt fun ζ => Ψ (r • ζ)) ξ
      = r ^ 2 * (gradNormSq Ψ (r • ξ) - ‖T ξ‖ ^ 2) := by
    simp only [gradNormSq, hcomp.fderiv, ← he, ← hT, hterm]
    rw [← Finset.mul_sum, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum,
      ← Finset.sum_mul, hT1, hone]
    ring
  rw [hsum]
  field_simp
  ring

end HarmonicMap
