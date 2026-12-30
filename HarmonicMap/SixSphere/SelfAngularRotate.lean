module

public import HarmonicMap.SixSphere.SelfAngularFrame
import Mathlib.Analysis.Normed.Module.FiniteDimension

/-!
# Angular rotations fixing the last axis

III.2A.1, `main.tex` lines 10425–10445. The orthogonal decomposition
determines the angular projection linearly. Pythagoras then shows that
rotating the angular component preserves the ambient norm.
-/

open scoped RealInnerProductSpace

public section

namespace HarmonicMap

local notation "𝔼" => EuclideanSpace ℝ (Fin 7)
local notation "𝔽" => EuclideanSpace ℝ (Fin 6)

/-- Extend an angular isometry to the ambient space while preserving height. -/
theorem self_angular_rotate (B : 𝔽 →ₗᵢ[ℝ] 𝔼) (a : 𝔼)
    (h : ∀ y, ⟪B y, a⟫ = (0 : ℝ)) (ha : ‖a‖ = 1) (p : 𝔼 → 𝔽)
    (hp : ∀ ξ : 𝔼, ξ = B (p ξ) + (⟪ξ, a⟫ : ℝ) • a) (R : 𝔽 ≃ₗᵢ[ℝ] 𝔽) :
    ∃ A : 𝔼 ≃ₗᵢ[ℝ] 𝔼, ∀ ξ, A ξ = B (R (p ξ)) + (⟪ξ, a⟫ : ℝ) • a := by
  have hb (ξ : 𝔼) : B (p ξ) = ξ - (⟪ξ, a⟫ : ℝ) • a := eq_sub_of_add_eq (hp ξ).symm
  have hadd (ξ η : 𝔼) : p (ξ + η) = p ξ + p η := by
    apply B.injective
    rw [map_add, hb, hb, hb, inner_add_left, add_smul, add_sub_add_comm]
  have hsmul (r : ℝ) (ξ : 𝔼) : p (r • ξ) = r • p ξ := by
    apply B.injective
    rw [map_smul, hb, hb, real_inner_smul_left, smul_sub, mul_smul]
  let A : 𝔼 →ₗᵢ[ℝ] 𝔼 :=
    { toFun := fun ξ => B (R (p ξ)) + (⟪ξ, a⟫ : ℝ) • a
      map_add' := by
        intro ξ η
        rw [hadd, map_add, map_add, inner_add_left, add_smul, add_add_add_comm]
      map_smul' := by
        intro r ξ
        rw [RingHom.id_apply, hsmul, map_smul, map_smul, real_inner_smul_left,
          smul_add, mul_smul]
      norm_map' := by
        intro ξ
        apply (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
        change ‖B (R (p ξ)) + (⟪ξ, a⟫ : ℝ) • a‖ ^ 2 = _
        rw [self_angular_norm B a h ha, R.norm_map, ← self_angular_norm B a h ha, ← hp] }
  exact ⟨A.toLinearIsometryEquiv rfl, fun _ => rfl⟩

end HarmonicMap
