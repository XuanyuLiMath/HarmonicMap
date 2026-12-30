module

public import HarmonicMap.SixSphere.SelfAngularSmooth
public import HarmonicMap.Defs.ConformalField
public import Mathlib.Analysis.InnerProductSpace.Adjoint
import HarmonicMap.Calculus.HomExt
import Mathlib.Tactic.Ring

/-!
# Target rotations on an angular slice

III.2A.2, `main.tex` lines 10572–10599. Project the strong coordinates
of the link onto the angular tangent space. The radial derivative of
the homogeneous extension vanishes, leaving the axial correction.
The calculation does not divide by the radius and includes both poles.
-/

open Metric
open scoped RealInnerProductSpace

public section

namespace HarmonicMap

local notation "𝔼" => EuclideanSpace ℝ (Fin 7)
local notation "𝔽" => EuclideanSpace ℝ (Fin 6)

/-- The frame identities and angular derivative used in the target current. -/
theorem self_target_slice {u : 𝔼 → 𝔼} (hu : IsSmoothLink 6 6 u)
    (B C : 𝔽 →ₗᵢ[ℝ] 𝔼) (a b : 𝔼) (h : ∀ v, ⟪B v, a⟫ = (0 : ℝ)) (ha : ‖a‖ = 1)
    (r z : ℝ) (hr : r ^ 2 + z ^ 2 = 1) (η : sphere (0 : 𝔽) 1) :
    let T := C.toContinuousLinearMap.comp B.toContinuousLinearMap.adjoint
    let F := fun w => B (r • w) + z • a
    let ξ := F η
    let U := fun w => u (F w)
    let p := C.toContinuousLinearMap.adjoint (u ξ)
    let g := (⟪(η : 𝔽), p⟫ : ℝ)
    let τ := (⟪u ξ, T ξ⟫ : ℝ)
    let Y := (⟪conformalField u a ξ, b⟫ : ℝ)
    T a = 0 ∧ T ξ = r • C η ∧ T.adjoint (u ξ) = B p ∧ τ = r * g ∧
      ⟪u ξ, C η⟫ = g ∧
      (1 - z ^ 2) * ⟪conformalField u (T.adjoint (u ξ)) ξ, b⟫ + z * τ * Y =
        r * ⟪fderiv ℝ (homExt U) η (p - g • (η : 𝔽)), b⟫ := by
  intro T F ξ U p g τ Y
  have hBa : B.toContinuousLinearMap.adjoint a = 0 := by
    refine ext_inner_left ℝ fun w => ?_
    rw [ContinuousLinearMap.adjoint_inner_right, inner_zero_right]
    exact h w
  have hBξ : B.toContinuousLinearMap.adjoint ξ = r • (η : 𝔽) := by
    refine ext_inner_left ℝ fun w => ?_
    rw [ContinuousLinearMap.adjoint_inner_right]
    change ⟪B w, B (r • (η : 𝔽)) + z • a⟫ = _
    rw [inner_add_right, real_inner_smul_right, h, mul_zero, add_zero, B.inner_map_map]
  have ht : T ξ = r • C η := by
    rw [show T ξ = C (B.toContinuousLinearMap.adjoint ξ) from rfl, hBξ, map_smul]
  have hp : T.adjoint (u ξ) = B p := by
    unfold T
    rw [ContinuousLinearMap.adjoint_comp, ContinuousLinearMap.adjoint_adjoint]
    rfl
  have hg : ⟪u ξ, C η⟫ = g := by
    unfold g p
    rw [ContinuousLinearMap.adjoint_inner_right, real_inner_comm]
    rfl
  have hτ : τ = r * g := by
    unfold τ
    rw [ht, real_inner_smul_right, hg]
  refine ⟨?_, ht, hp, hτ, hg, ?_⟩
  · change C (B.toContinuousLinearMap.adjoint a) = 0
    rw [hBa, map_zero]
  · obtain ⟨hξ, _, hd⟩ := (self_angular_smooth hu B a h ha r z hr).2 η η.2
    have h0 : fderiv ℝ (homExt u) ξ ξ = 0 :=
      fderiv_homExt_apply_self_eq_zero hu.contDiffOn (ne_of_mem_sphere hξ one_ne_zero)
    have hv : ⟪(η : 𝔽), p - g • (η : 𝔽)⟫ = (0 : ℝ) := by
      rw [inner_sub_right, real_inner_smul_right, real_inner_self_eq_norm_sq,
        mem_sphere_zero_iff_norm.mp η.2, one_pow, mul_one]
      exact sub_self g
    have he : B (r • (p - g • (η : 𝔽))) = r • B p - g • (ξ - z • a) := by
      rw [show ξ - z • a = B (r • (η : 𝔽)) by unfold ξ F; rw [add_sub_cancel_right],
        smul_sub, smul_comm r g, map_sub, map_smul, map_smul]
    have hd' : fderiv ℝ (homExt U) η (p - g • (η : 𝔽)) =
        fderiv ℝ (homExt u) ξ (r • B p - g • (ξ - z • a)) := by
      have hdv := hd (p - g • (η : 𝔽))
      rw [hv, zero_smul, sub_zero, he] at hdv
      exact hdv
    rw [hd', map_sub, map_smul, map_smul, map_sub, map_smul, h0, hp, hτ,
      show 1 - z ^ 2 = r ^ 2 from sub_eq_iff_eq_add.mpr hr.symm]
    simp only [inner_sub_left, real_inner_smul_left, inner_zero_left, Y, conformalField]
    ring

end HarmonicMap
