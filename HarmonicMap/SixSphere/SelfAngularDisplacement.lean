module

public import HarmonicMap.SixSphere.SelfAngularFrame
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Displacement from the angular unit vector

III.2A.1, `main.tex` lines 10446–10465. The scalar height defect
determines both the full squared displacement and the combined
squared norm of the tangential and axial components.
-/

open scoped RealInnerProductSpace

public section

namespace HarmonicMap

local notation "𝔼" => EuclideanSpace ℝ (Fin 7)
local notation "𝔽" => EuclideanSpace ℝ (Fin 6)

/-- Pointwise displacement and tangential projection identities in the angular frame. -/
theorem self_angular_displacement (B : 𝔽 →ₗᵢ[ℝ] 𝔼) (a : 𝔼)
    (h : ∀ v, ⟪B v, a⟫ = (0 : ℝ)) (ha : ‖a‖ = 1) (p ω : 𝔽) (y : ℝ)
    (hu : ‖B p + y • a‖ = 1) (hw : ‖ω‖ = 1) :
    let u := B p + y • a
    let g := (⟪ω, p⟫ : ℝ)
    let H := 1 - g
    let b := p - ω
    let t := p - g • ω
    ‖u - B ω‖ ^ 2 = 2 * H ∧ ⟪ω, b⟫ = -H ∧ 0 ≤ H ∧ H ≤ 2 ∧
      ⟪ω, t⟫ = 0 ∧ ‖t‖ ^ 2 + y ^ 2 = 2 * H - H ^ 2 ∧ ⟪u, B ω⟫ = g := by
  intro u g H b t
  change ‖u‖ = 1 at hu
  have hω : ‖B ω‖ = 1 := (B.norm_map ω).trans hw
  have hg : ⟪u, B ω⟫ = g := by
    unfold u g
    rw [real_inner_comm (B ω), inner_add_right, B.inner_map_map, real_inner_smul_right,
      h, mul_zero, add_zero]
  have hbound := abs_real_inner_le_norm u (B ω)
  rw [hg, hu, hω, one_mul] at hbound
  obtain ⟨hlo, hhi⟩ := abs_le.mp hbound
  refine ⟨?_, ?_, sub_nonneg.mpr hhi, ?_, ?_, ?_, hg⟩
  · rw [norm_sub_sq_real, hu, hω, hg]
    unfold H
    ring
  · unfold b H g
    rw [inner_sub_right, real_inner_self_eq_norm_sq, hw]
    ring
  · unfold H
    linarith only [hlo]
  · unfold t g
    rw [inner_sub_right, real_inner_smul_right, real_inner_self_eq_norm_sq, hw,
      one_pow, mul_one, sub_self]
  · have hp := self_angular_norm B a h ha p y
    change ‖u‖ ^ 2 = ‖p‖ ^ 2 + y ^ 2 at hp
    rw [hu] at hp
    unfold t H
    rw [norm_sub_sq_real, real_inner_smul_right, real_inner_comm ω p, norm_smul, hw,
      mul_one, Real.norm_eq_abs, sq_abs]
    unfold g
    linarith only [hp]

end HarmonicMap
