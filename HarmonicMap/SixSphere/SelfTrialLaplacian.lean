module

public import HarmonicMap.Defs.Calculus
import HarmonicMap.Calculus.Laplacian
import HarmonicMap.Calculus.LinearHomExt
import HarmonicMap.Sphere.RoundHarmonics
import Mathlib.Tactic.Module

/-!
# Laplacian of the cylindrical trial field

III.2A.4, `main.tex` lines 10730–10748. The height gradient is the
tangential projection of the axial vector. Applying the Laplacian
product rule twice yields the weighted linear field.
-/

open Metric
open scoped ContDiff Laplacian RealInnerProductSpace

public section

namespace HarmonicMap

local notation "𝔼" => EuclideanSpace ℝ (Fin 7)

/-- The negative Laplacian coefficient of the height-weighted angular field. -/
theorem self_trial_laplacian (a : 𝔼) (ha : ‖a‖ = 1) (T : 𝔼 →L[ℝ] 𝔼)
    (hT : T a = 0) (b₀ : ℝ) {ξ : 𝔼} (hξ : ξ ∈ sphere 0 1) :
    let z := fun x => (⟪x, a⟫ : ℝ)
    let v := fun x => (1 + b₀ * z x ^ 2) • T x
    Δ (homExt v) ξ = -(6 - 2 * b₀ + 24 * b₀ * z ξ ^ 2) • T ξ := by
  intro z v
  let Z := homExt z
  let L := homExt (fun x => T x)
  let W := fun x => Z x • L x
  let P := fun x => Z x • W x
  have he : (fun x : 𝔼 => innerSL ℝ a x) = z := by
    funext x
    rw [innerSL_apply_apply, real_inner_comm]
  have hξ₀ := ne_of_mem_sphere hξ one_ne_zero
  have ho : ({0}ᶜ : Set 𝔼) ∈ nhds ξ := isOpen_compl_singleton.mem_nhds hξ₀
  have cZ : ContDiffAt ℝ 2 Z ξ := by
    unfold Z
    rw [← he]
    exact ((contDiffOn_homExt_clm (d := 6) (innerSL ℝ a)).contDiffAt ho).of_le (by norm_cast)
  have cL : ContDiffAt ℝ 2 L ξ :=
    ((contDiffOn_homExt_clm (d := 6) T).contDiffAt ho).of_le (by norm_cast)
  have cW : ContDiffAt ℝ 2 W ξ := cZ.smul cL
  have cP : ContDiffAt ℝ 2 P ξ := cZ.smul cW
  have hZ : Z ξ = z ξ := by simp [Z, homExt, mem_sphere_zero_iff_norm.mp hξ]
  have hL : L ξ = T ξ := by simp [L, homExt, mem_sphere_zero_iff_norm.mp hξ]
  have ΔZ : Δ Z ξ = -6 * z ξ := by
    have h := laplacian_homExt_linear (innerSL ℝ a) ξ hξ
    rw [he, innerSL_apply_apply, real_inner_comm ξ a] at h
    norm_num [Z, z, smul_eq_mul] at h ⊢
    exact h
  have ΔL : Δ L ξ = (-6 : ℝ) • T ξ := by
    simpa only [finrank_euclideanSpace_fin, L, Nat.cast_ofNat,
      show (-(7 - 1) : ℝ) = -6 by norm_num] using laplacian_homExt_linear T ξ hξ
  have grad : gradient Z ξ = a - z ξ • ξ := by
    refine ext_inner_right ℝ fun w => ?_
    rw [inner_gradient_left, inner_sub_left, real_inner_smul_left]
    have h := conformalField_clm (d := 6) (innerSL ℝ a) w hξ
    rw [conformalField, he, innerSL_apply_apply, innerSL_apply_apply, smul_eq_mul,
      real_inner_comm ξ a, mul_comm] at h
    exact h
  have dZ : fderiv ℝ Z ξ (gradient Z ξ) = 1 - z ξ ^ 2 := by
    rw [grad, map_sub, map_smul, show fderiv ℝ Z ξ ξ = 0 from
      fderiv_homExt_apply_self_eq_zero
        (contDiffOn_homExt_of_contDiffOn (contDiff_id.inner ℝ contDiff_const).contDiffOn) hξ₀,
      smul_zero, sub_zero, ← inner_gradient_left, grad, inner_sub_left, real_inner_smul_left,
      real_inner_self_eq_norm_sq, ha, one_pow, pow_two]
  have dL : fderiv ℝ L ξ (gradient Z ξ) = -(z ξ • T ξ) := by
    rw [grad, map_sub, map_smul, show fderiv ℝ L ξ ξ = 0 from
      fderiv_homExt_apply_self_eq_zero (contDiffOn_homExt_clm (d := 6) T) hξ₀,
      smul_zero, sub_zero]
    have h := conformalField_clm (d := 6) T a hξ
    rw [hT, zero_sub] at h
    exact h
  have dW : fderiv ℝ W ξ (gradient Z ξ) = (1 - 2 * z ξ ^ 2) • T ξ := by
    unfold W
    rw [fderiv_fun_smul (cZ.differentiableAt (by norm_num)) (cL.differentiableAt (by norm_num)),
      add_apply, smul_apply, ContinuousLinearMap.smulRight_apply, dL, dZ, hZ, hL]
    module
  have ΔW : Δ W ξ = (-14 * z ξ) • T ξ := by
    unfold W
    rw [laplacian_fun_smul cZ cL, ΔL, dL, ΔZ, hZ, hL]
    module
  have ΔP : Δ P ξ = (2 - 24 * z ξ ^ 2) • T ξ := by
    unfold P
    rw [laplacian_fun_smul cZ cW, ΔW, dW, ΔZ, show W ξ = Z ξ • L ξ from rfl, hZ, hL]
    module
  have hv : homExt v = L + b₀ • P := by
    funext x
    simp only [homExt, v, L, P, W, Z, Pi.add_apply, Pi.smul_apply, add_smul,
      one_smul, mul_smul, pow_two]
  have cb : ContDiffAt ℝ 2 (b₀ • P) ξ := cP.const_smul b₀
  rw [hv, cL.laplacian_add cb, InnerProductSpace.laplacian_smul b₀ cP, ΔL, ΔP]
  module

end HarmonicMap
