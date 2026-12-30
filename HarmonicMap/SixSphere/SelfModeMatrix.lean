module

public import HarmonicMap.SixSphere.SelfAxesIsometry
public import HarmonicMap.Defs.CurrentOperator
import HarmonicMap.SixSphere.SelfMultiplierProjection
import HarmonicMap.Sphere.DirStep
import Mathlib.Tactic.Linarith

/-!
# Normalized quadratic tests for the second angular coordinate

III.2C.1, `main.tex` lines 11249–11276. The normalized quadratic represents
a pure second harmonic. In pairing with it, projecting a scalar function
before taking the inner product leaves the integral unchanged.
-/

open MeasureTheory Metric Finset
open scoped RealInnerProductSpace Matrix Matrix.Norms.Frobenius

public section

namespace HarmonicMap

local notation "𝔽" => EuclideanSpace ℝ (Fin (5 + 1))
local notation "𝕋" => sphere (0 : 𝔽) 1
local notation "σ" => sphereMeasure 𝔽
local notation "𝓛" => Lp ℝ 2 σ
local notation "𝕄" => Matrix (Fin 6) (Fin 6) ℝ

/-- Isometric matrix coordinate in the second scalar harmonic space. -/
theorem self_mode_matrix (T : 𝕄) (hs : Tᵀ = T) (ht : T.trace = 0) :
    ∃ φ ∈ sphericalHarmonic 5 2,
      (⇑φ =ᵐ[σ] fun η => Real.sqrt 24 * ⟪(η : 𝔽), Matrix.toEuclideanLin T η⟫) ∧
      ‖φ‖ ^ 2 = ‖T‖ ^ 2 := by
  let q := harmonicProj 5 2 (fun η : 𝕋 => ⟪(η : 𝔽), Matrix.toEuclideanLin T η⟫)
  let φ := Real.sqrt 24 • q
  have he : ⇑φ =ᵐ[σ] fun η => Real.sqrt 24 * ⟪(η : 𝔽), Matrix.toEuclideanLin T η⟫ := by
    filter_upwards [Lp.coeFn_smul (Real.sqrt 24) q, (self_multiplier_projection T hs ht).1]
      with η h₁ h₂
    unfold φ
    rw [h₁, Pi.smul_apply, smul_eq_mul, h₂]
  refine ⟨φ, Submodule.smul_mem _ _ (harmonicProj_mem 5 2 _), he, ?_⟩
  rw [← real_inner_self_eq_norm_sq, inner_eq_integral_of_aeeq _ _ he he]
  simp_rw [← sq]
  exact (self_axes_isometry T hs ht).1

/-- The matrix test against a scalar projection depends only on the original function. -/
theorem self_mode_matrix_test {g : 𝕋 → ℝ} (hg : MemLp g 2 σ) {T : 𝕄}
    {φ : 𝓛} (hφ : φ ∈ sphericalHarmonic 5 2)
    (he : ⇑φ =ᵐ[σ] fun η => Real.sqrt 24 * ⟪(η : 𝔽), Matrix.toEuclideanLin T η⟫) :
    ⟪φ, harmonicProj 5 2 g⟫ =
      ∫ η : 𝕋, (Real.sqrt 24 * ⟪(η : 𝔽), Matrix.toEuclideanLin T η⟫) * g η ∂σ := by
  rw [harmonicProj_of_ae_eq hg.coeFn_toLp.symm, ← Submodule.inner_starProjection_left_eq_right,
    Submodule.starProjection_eq_self_iff.mpr hφ, inner_eq_integral_of_aeeq _ _ he hg.coeFn_toLp]

private theorem matrix_norm (D : 𝕄) :
    ‖D‖ ^ 2 = ∑ i, ∑ j, D i j * D i j := by
  rw [Matrix.frobenius_norm_def, ← Real.sqrt_eq_rpow]
  simp only [Real.rpow_two, Real.norm_eq_abs, sq_abs, ← sq]
  exact Real.sq_sqrt (sum_nonneg fun _ _ => sum_nonneg fun _ _ => sq_nonneg _)

/-- Comparing two coordinates using the corresponding matrix and function tests. -/
theorem self_mode_matrix_compare (D W : 𝕄) (x y : 𝓛)
    (hx : ‖x‖ ^ 2 = ‖D‖ ^ 2) (hy : ‖y‖ ^ 2 = ‖W‖ ^ 2)
    (hd : ⟪x, x⟫ = ∑ i, ∑ j, D i j * W i j)
    (hw : ⟪y, x⟫ = ∑ i, ∑ j, W i j * W i j) :
    x = y := by
  rw [real_inner_self_eq_norm_sq, hx] at hd
  rw [← matrix_norm] at hw
  have h : 0 ≤ ∑ i, ∑ j, (D i j - W i j) ^ 2 :=
    sum_nonneg fun _ _ => sum_nonneg fun _ _ => sq_nonneg _
  simp only [sub_sq, mul_assoc, sum_add_distrib, sum_sub_distrib, ← mul_sum] at h
  simp only [sq, ← matrix_norm] at h
  rw [← hd] at h
  have hs := sq_nonneg ‖x - y‖
  rw [norm_sub_sq_real, real_inner_comm y x, hw, hx, hy] at hs
  apply sub_eq_zero.mp
  rw [← norm_eq_zero, ← sq_eq_zero_iff, norm_sub_sq_real, real_inner_comm y x, hw, hx, hy]
  linarith only [h, hs]

end HarmonicMap
