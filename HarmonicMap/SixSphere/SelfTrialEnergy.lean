module

public import HarmonicMap.SixSphere.SelfTrialGradient
import HarmonicMap.Link.AffineEnergy
import HarmonicMap.Sphere.OddTestFunction
import Mathlib.Tactic.Ring

/-!
# The unshifted and shifted densities of the trial profile

III.2A.4, `main.tex` lines 10730–10765. Project the derivative onto
the first six coordinates. The formula uses no inverse radius.
-/

open Metric
open scoped ContDiff RealInnerProductSpace

public section

namespace HarmonicMap

local notation "𝔼" => EuclideanSpace ℝ (Fin (6 + 1))

private theorem trial_projected_energy (a : 𝔼) (ha : ‖a‖ = 1) (T : 𝔼 →L[ℝ] 𝔼)
    (hn : ∀ x, ‖T x‖ ^ 2 = ‖x‖ ^ 2 - ⟪x, a⟫ ^ 2) {ξ : 𝔼} (hξ : ξ ∈ sphere 0 1) :
    gradNormSq (homExt T) ξ = 6 - (1 - ⟪ξ, a⟫ ^ 2) := by
  let z := fun x => (⟪x, a⟫ : ℝ)
  let I := ContinuousLinearMap.id ℝ 𝔼
  have hi : gradNormSq (homExt I) ξ = 6 := by
    rw [gradNormSq_homExt_affine I 0 I 1 (fun _ _ => (zero_add _).symm)
      (fun x y => (one_mul _).symm) ξ hξ]
    norm_num
  have he : (fun x : 𝔼 => innerSL ℝ a x) = z := by
    funext x
    rw [innerSL_apply_apply, real_inner_comm]
  have hd (w : 𝔼) : fderiv ℝ (homExt z) ξ w = ⟪w, a⟫ - ⟪ξ, w⟫ * ⟪ξ, a⟫ := by
    have h := conformalField_clm (d := 6) (innerSL ℝ a) w hξ
    rw [conformalField, he, innerSL_apply_apply, innerSL_apply_apply, smul_eq_mul,
      real_inner_comm w a, real_inner_comm ξ a] at h
    exact h
  have hz : gradNormSq (homExt z) ξ = 1 - ⟪ξ, a⟫ ^ 2 := by
    rw [← gradInner_self, gradInner_homExt_inner_right (contDiffOn_homExt_inner_left a) a hξ,
      hd a, real_inner_self_eq_norm_sq, ha, one_pow, pow_two]
  rw [← hi, ← hz]
  unfold gradNormSq
  rw [← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  let w := stdOrthonormalBasis ℝ 𝔼 i
  change ‖conformalField T w ξ‖ ^ 2 =
    ‖conformalField I w ξ‖ ^ 2 - ‖fderiv ℝ (homExt z) ξ w‖ ^ 2
  rw [conformalField_clm T w hξ, conformalField_clm I w hξ, hd, ← map_smul,
    ← map_sub, hn, inner_sub_left, real_inner_smul_left, Real.norm_eq_abs, sq_abs]
  rfl

/-- The term |dv|² + h|v|² equals J_k + 6k² at every point of the sphere. -/
theorem self_trial_energy (a : 𝔼) (ha : ‖a‖ = 1) (T : 𝔼 →L[ℝ] 𝔼)
    (hT : T a = 0) (hn : ∀ x, ‖T x‖ ^ 2 = ‖x‖ ^ 2 - ⟪x, a⟫ ^ 2)
    (b₀ : ℝ) {ξ : 𝔼} (hξ : ξ ∈ sphere 0 1) :
    let z := fun x => (⟪x, a⟫ : ℝ)
    let k := fun x => 1 + b₀ * z x ^ 2
    let v := fun x => k x • T x
    let x := z ξ ^ 2
    let s := 1 - x
    let J := s * (5.25 * k ξ ^ 2 - 4 * b₀ * x * k ξ + 4 * b₀ ^ 2 * x * s)
    gradNormSq (homExt v) ξ + hShift 6 * ‖v ξ‖ ^ 2 = J + 6 * k ξ ^ 2 := by
  intro z k v x s J
  obtain ⟨ck, hd⟩ := self_trial_gradient a ha b₀
  obtain ⟨dk, -⟩ := hd ξ hξ
  have hξ₀ := ne_of_mem_sphere hξ one_ne_zero
  have grad : gradient (homExt k) ξ = (2 * b₀ * z ξ) • (a - z ξ • ξ) := by
    refine ext_inner_right ℝ fun w => ?_
    rw [inner_gradient_left, dk, real_inner_smul_left, inner_sub_left, real_inner_smul_left]
    have he : (fun x : 𝔼 => innerSL ℝ a x) = z := by
      funext x
      rw [innerSL_apply_apply, real_inner_comm]
    have he' := conformalField_clm (d := 6) (innerSL ℝ a) w hξ
    rw [conformalField, he, innerSL_apply_apply, innerSL_apply_apply, smul_eq_mul,
      real_inner_comm ξ a, mul_comm] at he'
    rw [he']
  have hnξ : ‖ξ‖ = 1 := mem_sphere_zero_iff_norm.mp hξ
  have hs : ‖a - z ξ • ξ‖ ^ 2 = 1 - z ξ ^ 2 := by
    rw [norm_sub_sq_real, ha, real_inner_smul_right, norm_smul, hnξ, mul_one,
      Real.norm_eq_abs, sq_abs, real_inner_comm ξ a]
    unfold z
    ring
  have dg : fderiv ℝ (homExt T) ξ (a - z ξ • ξ) = -(z ξ • T ξ) := by
    rw [map_sub, map_smul, fderiv_homExt_apply_self_eq_zero
      (contDiffOn_homExt_clm (d := 6) T) hξ₀, smul_zero, sub_zero]
    have he := conformalField_clm (d := 6) T a hξ
    rw [hT, zero_sub] at he
    exact he
  have ho : ({0}ᶜ : Set 𝔼) ∈ nhds ξ := isOpen_compl_singleton.mem_nhds hξ₀
  have hc := (ck.contDiffAt ho).differentiableAt (by simp)
  have ht := ((contDiffOn_homExt_clm (d := 6) T).contDiffAt ho).differentiableAt (by simp)
  change gradNormSq (fun y => homExt k y • homExt T y) ξ + _ = _
  rw [gradNormSq_smul_apply _ _ hc ht, grad, map_smul, dg, norm_smul, mul_pow, hs,
    homExt_apply_sphere (d := 6) k hξ, homExt_apply_sphere (d := 6) T hξ,
    trial_projected_energy a ha T hn hξ, real_inner_smul_right, inner_neg_right,
    real_inner_smul_right, real_inner_self_eq_norm_sq]
  unfold J s x v z
  rw [norm_smul, mul_pow, hn, hnξ, Real.norm_eq_abs, sq_abs, Real.norm_eq_abs, sq_abs,
    show hShift 6 = 25 / 4 by norm_num [hShift]]
  ring

end HarmonicMap
