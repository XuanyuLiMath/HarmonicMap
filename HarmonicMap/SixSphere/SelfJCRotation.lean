module

public import HarmonicMap.Link.ArrayLinear
import HarmonicMap.SixSphere.SelfStrongRotation
import HarmonicMap.SixSphere.SelfStrongColumn
import HarmonicMap.Sphere.FirstMoment
import HarmonicMap.Sphere.OddTestFunction
import Mathlib.Tactic.Ring

/-!
# Rotation entries in the cost of the strong correction

III.2B.2, `main.tex` lines 11048–11061. Keep both squared components
in the constant rotation cost before estimating the residual. The two
mixed terms use the same first harmonic in the source direction.
-/

open Metric MeasureTheory
open scoped ContDiff Laplacian RealInnerProductSpace

public section

namespace HarmonicMap

local notation "𝔼" => EuclideanSpace ℝ (Fin (6 + 1))
local notation "𝕊" => sphere (0 : 𝔼) 1
local notation "μ" => sphereMeasure 𝔼

/-- The exact constant rotation cost and its mixed entry with the weighted projection. -/
theorem self_jc_rotation {u : 𝔼 → 𝔼} (hu : IsSmoothLink 6 6 u)
    (hharm : IsHarmonicMapOn (homExt u) (sphere 0 1)) (b c j : 𝔼)
    (hb : ‖b‖ = 1) (hj : ⟪j, b⟫ = (0 : ℝ)) :
    let y := fun ξ => (⟪u ξ, b⟫ : ℝ)
    let p := fun ξ => (⟪u ξ, j⟫ : ℝ)
    let C := fun _ : 𝔼 => j
    let U := fun ξ : 𝔼 => (⟪ξ, c⟫ : ℝ) • u ξ
    let h := hShift 6
    let A := fun g => arrayColumn (d := 6) u g 0 b
    reducedTrace (d := 6) 6 h u C 0 + 0.1 * shiftedJacobiForm h u (A C) =
      6.25 * ‖j‖ ^ 2 + (31.25 + 0.625) * (∫ ξ : 𝕊, p ξ ^ 2 ∂μ) +
        0.625 * ‖j‖ ^ 2 * (∫ ξ : 𝕊, y ξ ^ 2 ∂μ) ∧
    2 * (reducedBilin (d := 6) 6 h u C 0 U 0 + 0.1 * shiftedJacobiBilin h u (A C) (A U)) =
      76.25 * ⟪j, firstHarmonic u c⟫ / 7 := by
  intro y p C U h A
  have hC : ContDiffOn ℝ ∞ (homExt C) {0}ᶜ := contDiffOn_const
  have hs : h = 6.25 := by norm_num [h, hShift]
  constructor
  · have cu := continuous_sphere_restrict hu.contDiffOn.continuousOn
    have ip : Integrable (fun ξ : 𝕊 => p ξ ^ 2) μ :=
      integrable_sphere_of_continuous 6 _ ((cu.inner continuous_const).pow 2)
    have iy : Integrable (fun ξ : 𝕊 => y ξ ^ 2) μ :=
      integrable_sphere_of_continuous 6 _ ((cu.inner continuous_const).pow 2)
    have ht : reducedTrace (d := 6) 6 h u C 0 =
        h * (‖j‖ ^ 2 + (6 - 1) * ∫ ξ : 𝕊, p ξ ^ 2 ∂μ) := by
      rw [← reducedBilin_diag]
      refine (reducedBilin_const hu hharm 6 h j hC 0).trans ?_
      change h * (∫ ξ : 𝕊, ⟪j, j⟫ + (6 - 1) * (p ξ * p ξ) ∂μ) = _
      simp only [← sq, real_inner_self_eq_norm_sq]
      rw [integral_add (integrable_const _) (ip.const_mul _), integral_const_mul]
      simp
    have hr : shiftedJacobiForm h u (A C) =
        h * ((∫ ξ : 𝕊, p ξ ^ 2 ∂μ) + (∫ ξ : 𝕊, y ξ ^ 2 ∂μ) * ‖j‖ ^ 2) := by
      rw [← shiftedJacobiBilin_self]
      refine (self_strong_rotation hu hharm h b j hb hj hC (fun _ => hj)).trans ?_
      change (∫ ξ : 𝕊, h * (p ξ * p ξ + y ξ ^ 2 * ⟪j, j⟫) ∂μ) = _
      simp only [← sq, real_inner_self_eq_norm_sq]
      rw [integral_const_mul, integral_add ip (iy.mul_const _), integral_mul_const]
    rw [ht, hr, hs]
    ring
  · let f := fun ξ : 𝔼 => (⟪ξ, c⟫ : ℝ)
    have hf : ContDiffOn ℝ ∞ (homExt f) {0}ᶜ := contDiffOn_homExt_inner_left c
    have hU : ContDiffOn ℝ ∞ (homExt U) {0}ᶜ := hf.smul hu.contDiffOn
    have ht : reducedBilin (d := 6) 6 h u C 0 U 0 = h * (6 * ∫ ξ : 𝕊, f ξ * p ξ ∂μ) := by
      refine (reducedBilin_const hu hharm 6 h j hU 0).trans ?_
      refine congrArg (h * ·) ?_
      rw [← integral_const_mul]
      refine integral_congr_ae (.of_forall fun ξ => ?_)
      simp only [U, f, p, real_inner_smul_right, real_inner_self_eq_norm_sq,
        mem_sphere_zero_iff_norm.mp (hu.mapsTo_sphere ξ ξ.2), real_inner_comm (u ξ) j]
      ring
    have hd (ξ : 𝔼) (_ : ξ ∈ sphere 0 1) : -Δ (homExt C) ξ = 0 := by
      simp [show homExt C = fun _ => j from rfl]
    have dg (v : 𝔼 → 𝔼) (ξ : 𝔼) : gradInner (homExt C) (homExt v) ξ = 0 := by
      simp [gradInner, show homExt C = fun _ => j from rfl]
    have dg' (ξ : 𝔼) : gradInner (homExt u) (homExt C) ξ = 0 := by
      rw [gradInner_comm, dg]
    have hr : shiftedJacobiBilin h u (A C) (A U) = h * ∫ ξ : 𝕊, f ξ * p ξ ∂μ := by
      refine (self_strong_column hu hharm h b hb hC (fun _ => hj) (fun _ => 0) hd hf).trans ?_
      simp only [dg, dg', inner_zero_right, mul_zero, zero_add, sub_zero, integral_zero, add_zero]
      rw [← integral_const_mul]
      refine integral_congr_ae (.of_forall fun ξ => ?_)
      simp only [C, p]
      ring
    have hm : (∫ ξ : 𝕊, f ξ * p ξ ∂μ) = ⟪j, firstHarmonic u c⟫ / 7 := by
      unfold f p
      rw [sphere_integral_inner_mul_inner hu.contDiffOn, real_inner_comm j (firstHarmonic u c)]
      norm_num
    rw [ht, hr, hm, hs]
    ring

end HarmonicMap
