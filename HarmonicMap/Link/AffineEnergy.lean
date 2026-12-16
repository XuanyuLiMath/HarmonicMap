module

public import HarmonicMap.Defs.Calculus
public import Mathlib.Analysis.InnerProductSpace.Calculus
public import Mathlib.Analysis.Calculus.Deriv.Inv
public import Mathlib.Analysis.SpecialFunctions.Sqrt

/-!
# Affine maps with unit norm on the sphere

`main.tex` lines 351–352. If `ξ ↦ b + A ξ` has unit norm on `S^d`, then `‖A ξ‖² = 1 - ‖b‖²` on
`S^d` (antipodal / parallelogram step); a linear map with constant `‖A ξ‖² = c` on the sphere is
`c`-conformal; and an affine map with `c`-conformal linear part has energy density
`|∇u|² = c (dim E - 1) = c d` on `S^d`. General source and target spaces.
-/

open Metric
open scoped RealInnerProductSpace

@[expose] public section

namespace HarmonicMap

/-- Antipodal step: `‖b + A ξ‖ = 1` on the sphere forces `‖A ξ‖² = 1 - ‖b‖²` there. -/
theorem normSq_apply_of_affine_unit {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F] (A : E →L[ℝ] F) (b : F)
    (hunit : ∀ ξ ∈ sphere (0 : E) 1, ‖b + A ξ‖ = 1) (ξ : E) (hξ : ξ ∈ sphere (0 : E) 1) :
    ‖A ξ‖ ^ 2 = 1 - ‖b‖ ^ 2 := by
  have hnξ : ‖ξ‖ = 1 := mem_sphere_zero_iff_norm.mp hξ
  have hξ' : (-ξ) ∈ sphere (0 : E) 1 :=
    mem_sphere_zero_iff_norm.mpr (by rw [norm_neg]; exact hnξ)
  have h1 : ‖b + A ξ‖ = 1 := hunit ξ hξ
  have h2 : ‖b - A ξ‖ = 1 := by
    have h := hunit (-ξ) hξ'
    rwa [map_neg, ← sub_eq_add_neg] at h
  have e1 : ‖b + A ξ‖ ^ 2 = 1 := by rw [h1]; norm_num
  have e2 : ‖b - A ξ‖ ^ 2 = 1 := by rw [h2]; norm_num
  rw [norm_add_sq_real] at e1
  rw [norm_sub_sq_real] at e2
  linarith

/-- Polarization: `‖A ξ‖² = c` on the unit sphere gives `⟪A x, A y⟫ = c ⟪x, y⟫`. -/
theorem inner_apply_of_normSq_sphere {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F] (A : E →L[ℝ] F) (c : ℝ)
    (h : ∀ ξ ∈ sphere (0 : E) 1, ‖A ξ‖ ^ 2 = c) (x y : E) :
    ⟪A x, A y⟫ = c * ⟪x, y⟫ := by
  -- Homogeneity: `‖A z‖² = c ‖z‖²` for all `z`, by scaling `z` onto the unit sphere.
  have hnorm : ∀ z : E, ‖A z‖ ^ 2 = c * ‖z‖ ^ 2 := by
    intro z
    rcases eq_or_ne z 0 with hz | hz
    · subst hz; simp
    · have hzn : ‖z‖ ≠ 0 := norm_ne_zero_iff.mpr hz
      have hξ : (‖z‖⁻¹ : ℝ) • z ∈ sphere (0 : E) 1 :=
        mem_sphere_zero_iff_norm.mpr (norm_smul_inv_norm hz)
      have hc := h ((‖z‖⁻¹ : ℝ) • z) hξ
      rw [A.map_smul, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr (norm_nonneg z)),
        inv_mul_eq_div, div_pow, div_eq_iff (pow_ne_zero 2 hzn)] at hc
      exact hc
  -- Polarization from the parallelogram-type identity `‖·+·‖² = ‖·‖² + 2⟪·,·⟫ + ‖·‖²`.
  have hpolar := norm_add_sq_real (A x) (A y)
  rw [← A.map_add x y, hnorm (x + y), hnorm x, hnorm y, norm_add_sq_real x y] at hpolar
  linear_combination -hpolar / 2

/-
Ported helper lemmas: the Fréchet derivative of the radial normalization `y ↦ ‖y‖⁻¹ • y`.
Source: qinz1yang/differential-geometry, commit 260d78bde1734eea2c25ed8b015c254d680f481f,
file `DifferentialGeometry/Analysis/InnerProductSpace/Radial.lean`
(https://github.com/qinz1yang/differential-geometry). Authors: The DifferentialGeometry
contributors (Copyright 2026, per the repository NOTICE). License: Apache-2.0.
Copied as `private` helpers (names suffixed `_port`) and adapted to our pinned Mathlib.
-/

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

private theorem hasFDerivAt_norm_aux_port {x : E} (hx : x ≠ 0) :
    HasFDerivAt (fun y : E => ‖y‖) (innerSL ℝ (‖x‖⁻¹ • x)) x := by
  have hsq : HasFDerivAt (fun y : E => ‖y‖ ^ 2) (2 • innerSL ℝ x) x :=
    (hasStrictFDerivAt_norm_sq x).hasFDerivAt
  have hsqrt : HasDerivAt Real.sqrt (1 / (2 * Real.sqrt (‖x‖ ^ 2))) (‖x‖ ^ 2) :=
    Real.hasDerivAt_sqrt (pow_ne_zero 2 (norm_ne_zero_iff.mpr hx))
  have hcomp := hsqrt.hasFDerivAt.comp x hsq
  have hfun : (Real.sqrt ∘ fun y : E => ‖y‖ ^ 2) = fun y : E => ‖y‖ := by
    funext y
    exact Real.sqrt_sq (norm_nonneg y)
  rw [hfun] at hcomp
  have hf' : ContinuousLinearMap.toSpanSingleton ℝ (1 / (2 * Real.sqrt (‖x‖ ^ 2))) ∘L
      (2 • innerSL ℝ x) = innerSL ℝ (‖x‖⁻¹ • x) := by
    ext v
    simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.toSpanSingleton_apply,
      innerSL_apply_apply, real_inner_smul_left, smul_apply]
    rw [Real.sqrt_sq (norm_nonneg x), nsmul_eq_mul, smul_eq_mul]
    field_simp
    ring
  rw [hf'] at hcomp
  exact hcomp

private noncomputable def normalizeDeriv_port (x : E) : E →L[ℝ] E :=
  ‖x‖⁻¹ • ContinuousLinearMap.id ℝ E +
    ((innerSL ℝ (‖x‖⁻¹ • x)).smulRight (-(‖x‖⁻¹) ^ 2)).smulRight x

private theorem hasFDerivAt_normalize_port {x : E} (hx : x ≠ 0) :
    HasFDerivAt (fun y : E => ‖y‖⁻¹ • y) (normalizeDeriv_port x) x := by
  have hinv : HasDerivAt (fun t : ℝ => t⁻¹) (-(‖x‖⁻¹) ^ 2) ‖x‖ := by
    have h := hasDerivAt_inv (x := ‖x‖) (norm_ne_zero_iff.mpr hx)
    simpa [inv_pow] using h
  have hcomp := hinv.hasFDerivAt.comp x (hasFDerivAt_norm_aux_port hx)
  have hc : HasFDerivAt (fun y : E => ‖y‖⁻¹)
      ((innerSL ℝ (‖x‖⁻¹ • x)).smulRight (-(‖x‖⁻¹) ^ 2)) x := by
    rw [ContinuousLinearMap.toSpanSingleton_comp] at hcomp
    exact hcomp
  have hf : HasFDerivAt (fun y : E => y) (ContinuousLinearMap.id ℝ E) x :=
    hasFDerivAt_id x
  have h := hc.smul hf
  have hfun : ((fun y : E => ‖y‖⁻¹) • (fun y : E => y)) =
      fun y : E => ‖y‖⁻¹ • y := by
    funext y
    rfl
  exact h.congr_of_eventuallyEq (Filter.EventuallyEq.of_eq hfun)

private theorem fderiv_normalize_apply_port {x : E} (hx : x ≠ 0) (v : E) :
    fderiv ℝ (fun y : E => ‖y‖⁻¹ • y) x v =
      ‖x‖⁻¹ • v - (‖x‖ ^ 3)⁻¹ • (inner ℝ x v) • x := by
  rw [(hasFDerivAt_normalize_port hx).fderiv]
  simp only [normalizeDeriv_port, add_apply, smul_apply,
    ContinuousLinearMap.id_apply, ContinuousLinearMap.smulRight_apply, innerSL_apply_apply,
    real_inner_smul_left, smul_eq_mul]
  have hcoef : ‖x‖⁻¹ * inner ℝ x v * -(‖x‖⁻¹) ^ 2 =
      -((‖x‖ ^ 3)⁻¹ * inner ℝ x v) := by
    rw [← inv_pow]
    ring
  rw [hcoef, sub_eq_add_neg, neg_smul, mul_smul]

/-- Energy density of an affine link with `c`-conformal linear part: `|∇u|² = c (dim E - 1)`. -/
theorem gradNormSq_homExt_affine {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F]
    (u : E → F) (b : F) (A : E →L[ℝ] F) (c : ℝ)
    (haff : ∀ ξ ∈ sphere (0 : E) 1, u ξ = b + A ξ) (hA : ∀ x y : E, ⟪A x, A y⟫ = c * ⟪x, y⟫)
    (ξ : E) (hξ : ξ ∈ sphere (0 : E) 1) :
    gradNormSq (homExt u) ξ = c * ((Module.finrank ℝ E : ℝ) - 1) := by
  have hnξ : ‖ξ‖ = 1 := mem_sphere_zero_iff_norm.mp hξ
  have hne : ξ ≠ 0 := by
    intro h; rw [h, norm_zero] at hnξ; exact one_ne_zero hnξ.symm
  -- `‖A z‖² = c ‖z‖²` for every `z`.
  have hAnorm : ∀ z : E, ‖A z‖ ^ 2 = c * ‖z‖ ^ 2 := by
    intro z
    rw [← real_inner_self_eq_norm_sq (A z), hA z z, real_inner_self_eq_norm_sq z]
  -- `homExt u` coincides with `x ↦ b + A (‖x‖⁻¹ • x)` near `ξ`.
  have hEq : (homExt u) =ᶠ[nhds ξ] (fun x : E => b + A (‖x‖⁻¹ • x)) := by
    refine Filter.eventuallyEq_of_mem (s := {x : E | x ≠ 0}) (isOpen_ne.mem_nhds hne) ?_
    intro x hx
    have hx0 : x ≠ 0 := hx
    have hsph : (‖x‖⁻¹ • x) ∈ sphere (0 : E) 1 :=
      mem_sphere_zero_iff_norm.mpr (norm_smul_inv_norm hx0)
    simp only [homExt]
    exact haff _ hsph
  -- The Fréchet derivative of `homExt u` at `ξ`.
  have h2 : HasFDerivAt (fun x : E => b + A (‖x‖⁻¹ • x))
      (A.comp (normalizeDeriv_port ξ)) ξ :=
    (A.comp_hasFDerivAt (hasFDerivAt_normalize_port hne)).const_add b
  have hHE : HasFDerivAt (homExt u) (A.comp (normalizeDeriv_port ξ)) ξ :=
    h2.congr_of_eventuallyEq hEq
  have hfderiv : fderiv ℝ (homExt u) ξ = A.comp (normalizeDeriv_port ξ) := hHE.fderiv
  -- The derivative applied to any `v` is `A v - ⟪ξ, v⟫ • A ξ` (using `‖ξ‖ = 1`).
  have hval : ∀ v : E, fderiv ℝ (homExt u) ξ v = A v - (inner ℝ ξ v) • A ξ := by
    intro v
    rw [hfderiv, ContinuousLinearMap.comp_apply]
    have hnd : normalizeDeriv_port ξ v = fderiv ℝ (fun y : E => ‖y‖⁻¹ • y) ξ v := by
      rw [(hasFDerivAt_normalize_port hne).fderiv]
    rw [hnd, fderiv_normalize_apply_port hne v, hnξ]
    simp only [inv_one, one_pow, one_smul]
    rw [map_sub, map_smul]
  -- Termwise computation.
  have key : ∀ i, ‖fderiv ℝ (homExt u) ξ (stdOrthonormalBasis ℝ E i)‖ ^ 2
      = c - c * (inner ℝ ξ (stdOrthonormalBasis ℝ E i) : ℝ) ^ 2 := by
    intro i
    rw [hval (stdOrthonormalBasis ℝ E i), norm_sub_sq_real,
      hAnorm (stdOrthonormalBasis ℝ E i), (stdOrthonormalBasis ℝ E).norm_eq_one i,
      real_inner_smul_right, hA (stdOrthonormalBasis ℝ E i) ξ,
      real_inner_comm ξ (stdOrthonormalBasis ℝ E i),
      norm_smul, mul_pow, hAnorm ξ, hnξ, Real.norm_eq_abs, sq_abs]
    ring
  -- Parseval: `∑ ⟪ξ, eᵢ⟫² = ‖ξ‖² = 1`.
  have hpars : ∑ i, (inner ℝ ξ (stdOrthonormalBasis ℝ E i) : ℝ) ^ 2 = 1 := by
    have h := (stdOrthonormalBasis ℝ E).sum_inner_mul_inner ξ ξ
    rw [real_inner_self_eq_norm_sq, hnξ, one_pow] at h
    rw [← h]
    refine Finset.sum_congr rfl (fun i _ => ?_)
    rw [real_inner_comm ξ (stdOrthonormalBasis ℝ E i), sq]
  -- Assemble the sum.
  simp only [gradNormSq]
  rw [Finset.sum_congr rfl (fun i _ => key i), Finset.sum_sub_distrib, ← Finset.mul_sum, hpars,
    Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  ring

end HarmonicMap
